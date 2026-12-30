module

/-!
# Domination Game Definitions and Core Lemmas (`Std`-free pure `Init`)

Matches the exact game semantics of `Arxiv/2010.14273/DominationGame.lean`:
- A position is a set `D : Fin n -> Bool` of already-dominated vertices.
- A move `v : Fin n` is legal iff its closed neighborhood `closedNbr G v` is not contained in `D`.
- Playing `v` transitions to `D union closedNbr G v`.
- Dominator minimizes and Staller maximizes the number of remaining moves, starting from
  `D = empty`, `dominatorTurn = true`, with fuel `n`.
-/

@[expose] public section

namespace DomGame

/-- A finite simple graph on `Fin n` given by a symmetric irreflexive adjacency relation. -/
structure Graph (n : Nat) where
  adj : Fin n → Fin n → Bool
  symm : ∀ u v, adj u v = adj v u
  loopless : ∀ v, adj v v = false

/-- A subset of `Fin n` represented as its indicator function. -/
abbrev DomSet (n : Nat) := Fin n → Bool

def emptySet {n : Nat} : DomSet n := fun _ => false

def univSet {n : Nat} : DomSet n := fun _ => true

def isUniv {n : Nat} (D : DomSet n) : Bool :=
  (List.finRange n).all D

theorem isUniv_eq_true_iff {n : Nat} (D : DomSet n) :
    isUniv D = true ↔ D = univSet := by
  unfold isUniv univSet
  rw [List.all_eq_true]
  constructor
  · intro h; funext v; exact h v (List.mem_finRange v)
  · intro h v _; rw [h]

def closedNbr {n : Nat} (G : Graph n) (v u : Fin n) : Bool :=
  (u == v) || G.adj v u

theorem closedNbr_self {n : Nat} (G : Graph n) (v : Fin n) :
    closedNbr G v v = true := by
  simp [closedNbr]

def isLegal {n : Nat} (G : Graph n) (D : DomSet n) (v : Fin n) : Bool :=
  (List.finRange n).any fun u => closedNbr G v u && !D u

theorem isLegal_eq_true_iff {n : Nat} (G : Graph n) (D : DomSet n) (v : Fin n) :
    isLegal G D v = true ↔ ∃ u : Fin n, closedNbr G v u = true ∧ D u = false := by
  unfold isLegal
  rw [List.any_eq_true]
  constructor
  · rintro ⟨u, _, hu⟩
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hu
    exact ⟨u, hu.1, hu.2⟩
  · rintro ⟨u, hc, hD⟩
    exact ⟨u, List.mem_finRange u, by simp [hc, hD]⟩

def play {n : Nat} (G : Graph n) (D : DomSet n) (v : Fin n) : DomSet n :=
  fun u => D u || closedNbr G v u

def legalMoves {n : Nat} (G : Graph n) (D : DomSet n) : List (Fin n) :=
  (List.finRange n).filter (isLegal G D)

theorem mem_legalMoves_iff {n : Nat} (G : Graph n) (D : DomSet n) (v : Fin n) :
    v ∈ legalMoves G D ↔ isLegal G D v = true := by
  unfold legalMoves
  rw [List.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨List.mem_finRange v, h⟩⟩

def minList (a : Nat) : List Nat → Nat
  | [] => a
  | b :: bs => minList (Nat.min a b) bs

def maxList (a : Nat) : List Nat → Nat
  | [] => a
  | b :: bs => maxList (Nat.max a b) bs

theorem le_minList {a : Nat} {xs : List Nat} {m : Nat}
    (ha : m ≤ a) (hxs : ∀ x ∈ xs, m ≤ x) : m ≤ minList a xs := by
  induction xs generalizing a with
  | nil => exact ha
  | cons b bs ih =>
    apply ih
    · exact Nat.le_min.mpr ⟨ha, hxs b (List.mem_cons_self ..)⟩
    · intro x hx; exact hxs x (List.mem_cons_of_mem b hx)

theorem minList_le_head {a : Nat} {xs : List Nat} : minList a xs ≤ a := by
  induction xs generalizing a with
  | nil => exact Nat.le_refl a
  | cons b bs ih => exact Nat.le_trans (ih) (Nat.min_le_left a b)

theorem minList_le_mem {a : Nat} {xs : List Nat} {x : Nat} (hx : x ∈ xs) :
    minList a xs ≤ x := by
  induction xs generalizing a with
  | nil => cases hx
  | cons b bs ih =>
    cases List.mem_cons.mp hx with
    | inl h =>
      subst h
      exact Nat.le_trans (@minList_le_head (Nat.min a x) bs) (Nat.min_le_right a x)
    | inr h => exact ih h

theorem le_maxList_head {a : Nat} {xs : List Nat} : a ≤ maxList a xs := by
  induction xs generalizing a with
  | nil => exact Nat.le_refl a
  | cons b bs ih => exact Nat.le_trans (Nat.le_max_left a b) ih

theorem le_maxList_mem {a : Nat} {xs : List Nat} {x : Nat} (hx : x ∈ xs) :
    x ≤ maxList a xs := by
  induction xs generalizing a with
  | nil => cases hx
  | cons b bs ih =>
    cases List.mem_cons.mp hx with
    | inl h =>
      subst h
      exact Nat.le_trans (Nat.le_max_right a x) le_maxList_head
    | inr h => exact ih h

theorem maxList_le {a : Nat} {xs : List Nat} {M : Nat}
    (ha : a ≤ M) (hxs : ∀ x ∈ xs, x ≤ M) : maxList a xs ≤ M := by
  induction xs generalizing a with
  | nil => exact ha
  | cons b bs ih =>
    apply ih
    · exact Nat.max_le.mpr ⟨ha, hxs b (List.mem_cons_self ..)⟩
    · intro x hx; exact hxs x (List.mem_cons_of_mem b hx)

/-- Exact domination game value matching `Arxiv/2010.14273/DominationGame.lean`. -/
def gameValue {n : Nat} (G : Graph n) : Nat → Bool → DomSet n → Nat
  | 0, _, _ => 0
  | k + 1, dominatorTurn, D =>
    if isUniv D then 0
    else
      match legalMoves G D with
      | [] => 0
      | v0 :: vs =>
        let vals := vs.map fun v => gameValue G k (!dominatorTurn) (play G D v)
        let v0val := gameValue G k (!dominatorTurn) (play G D v0)
        1 + if dominatorTurn then minList v0val vals else maxList v0val vals

/-- The game domination number `gamma_g(G)`. -/
def gameDominationNumber {n : Nat} (G : Graph n) : Nat :=
  gameValue G n true emptySet

/-- Exact `ceil(n / 2)` for natural numbers. -/
def ceilHalf (n : Nat) : Nat := (n + 1) / 2

theorem ceilHalf_spec (n : Nat) : n ≤ 2 * ceilHalf n ∧ 2 * ceilHalf n ≤ n + 1 := by
  unfold ceilHalf; omega

/-- Vertex degree in `G`. -/
def deg {n : Nat} (G : Graph n) (v : Fin n) : Nat :=
  ((List.finRange n).filter (fun u => G.adj v u)).length

/-- Minimum degree at least 2. -/
def MinDegTwo {n : Nat} (G : Graph n) : Prop :=
  ∀ v : Fin n, 2 ≤ deg G v

/-- Reachability in `G` via finite edge steps. -/
inductive Reach {n : Nat} (G : Graph n) : Fin n → Fin n → Prop where
  | refl (v : Fin n) : Reach G v v
  | step {u v w : Fin n} : G.adj u v = true → Reach G v w → Reach G u w

theorem Reach.trans {n : Nat} {G : Graph n} {u v w : Fin n}
    (h1 : Reach G u v) (h2 : Reach G v w) : Reach G u w := by
  induction h1 with
  | refl _ => exact h2
  | step hadj _ ih => exact Reach.step hadj (ih h2)

theorem Reach.symm {n : Nat} {G : Graph n} {u v : Fin n} (h : Reach G u v) : Reach G v u := by
  induction h with
  | refl v => exact Reach.refl v
  | step hadj _ ih =>
    apply ih.trans
    refine Reach.step ?_ (Reach.refl _)
    rw [G.symm]; exact hadj

/-- Graph connectedness. -/
def IsConnected {n : Nat} (G : Graph n) : Prop :=
  ∀ u v : Fin n, Reach G u v

/-! ## Inductive Lower-Bound Witness (`StallerForces`) and Continuation Principle -/

/-- `StallerForces G D domTurn m` means Staller can force at least `m` further moves from `D`. -/
inductive StallerForces {n : Nat} (G : Graph n) : DomSet n → Bool → Nat → Prop where
  | zero (D : DomSet n) (t : Bool) : StallerForces G D t 0
  | dom {D : DomSet n} {m : Nat}
      (hex : ∃ v : Fin n, isLegal G D v = true)
      (hrep : ∀ v : Fin n, isLegal G D v = true → StallerForces G (play G D v) false m) :
      StallerForces G D true (m + 1)
  | stal {D : DomSet n} {m : Nat}
      (v : Fin n) (hleg : isLegal G D v = true)
      (hnext : StallerForces G (play G D v) true m) :
      StallerForces G D false (m + 1)

theorem not_isUniv_of_isLegal {n : Nat} {G : Graph n} {D : DomSet n} {v : Fin n}
    (h : isLegal G D v = true) : isUniv D = false := by
  rcases (isLegal_eq_true_iff G D v).mp h with ⟨u, _, hDu⟩
  cases hu : isUniv D with
  | false => rfl
  | true =>
    have := (isUniv_eq_true_iff D).mp hu
    rw [this] at hDu; cases hDu

theorem StallerForces_le_gameValue {n : Nat} {G : Graph n} :
    ∀ {D : DomSet n} {t : Bool} {m k : Nat},
      StallerForces G D t m → m ≤ k → m ≤ gameValue G k t D := by
  intro D t m k hsf hmk
  induction hsf generalizing k with
  | zero _ _ => exact Nat.zero_le _
  | @dom D m hex hrep ih =>
    cases k with
    | zero => omega
    | succ k' =>
      unfold gameValue
      rcases hex with ⟨v0, hv0⟩
      rw [not_isUniv_of_isLegal hv0]
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_true]
      have hmem0 : v0 ∈ legalMoves G D := (mem_legalMoves_iff G D v0).mpr hv0
      cases hlm : legalMoves G D with
      | nil => rw [hlm] at hmem0; cases hmem0
      | cons w ws =>
        dsimp only
        rw [Nat.add_comm 1]
        apply Nat.succ_le_succ
        apply le_minList
        · apply ih w ((mem_legalMoves_iff G D w).mp (by rw [hlm]; exact List.mem_cons_self ..))
          omega
        · intro x hx
          rcases List.mem_map.mp hx with ⟨v, hv, rfl⟩
          apply ih v ((mem_legalMoves_iff G D v).mp (by rw [hlm]; exact List.mem_cons_of_mem w hv))
          omega
  | @stal D m v0 hv0 hnext ih =>
    cases k with
    | zero => omega
    | succ k' =>
      unfold gameValue
      rw [not_isUniv_of_isLegal hv0]
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]
      have hmem0 : v0 ∈ legalMoves G D := (mem_legalMoves_iff G D v0).mpr hv0
      cases hlm : legalMoves G D with
      | nil => rw [hlm] at hmem0; cases hmem0
      | cons w ws =>
        dsimp only
        rw [Nat.add_comm 1]
        apply Nat.succ_le_succ
        have hstep : m ≤ gameValue G k' true (play G D v0) := ih (by omega)
        rw [hlm] at hmem0
        cases List.mem_cons.mp hmem0 with
        | inl h =>
          subst h
          exact Nat.le_trans hstep le_maxList_head
        | inr h =>
          apply Nat.le_trans hstep
          apply le_maxList_mem
          exact List.mem_map_of_mem (f := fun v => gameValue G k' true (play G D v)) h

/-- Subset relation on dominated sets (`sub D1 D2` means every vertex dominated in `D1` is in `D2`,
    equivalently white set of `D2` is a subset of white set of `D1`). -/
def subSet {n : Nat} (D1 D2 : DomSet n) : Prop :=
  ∀ u : Fin n, D1 u = true → D2 u = true

theorem subSet_play {n : Nat} {G : Graph n} {D1 D2 : DomSet n} (h : subSet D1 D2) (v : Fin n) :
    subSet (play G D1 v) (play G D2 v) := by
  intro u hu
  unfold play at hu ⊢
  rcases Bool.or_eq_true _ _ |>.mp hu with h1 | h2
  · exact Bool.or_eq_true _ _ |>.mpr (Or.inl (h u h1))
  · exact Bool.or_eq_true _ _ |>.mpr (Or.inr h2)

theorem subSet_play_left {n : Nat} {G : Graph n} {D1 D2 : DomSet n} (h : subSet D1 D2) (v : Fin n) :
    subSet D1 (play G D2 v) := by
  intro u hu
  unfold play
  exact Bool.or_eq_true _ _ |>.mpr (Or.inl (h u hu))

theorem isLegal_of_subSet {n : Nat} {G : Graph n} {D1 D2 : DomSet n} (h : subSet D1 D2)
    {v : Fin n} (hleg : isLegal G D2 v = true) : isLegal G D1 v = true := by
  rcases (isLegal_eq_true_iff G D2 v).mp hleg with ⟨u, hc, hD2⟩
  refine (isLegal_eq_true_iff G D1 v).mpr ⟨u, hc, ?_⟩
  cases hD1 : D1 u with
  | false => rfl
  | true =>
    have := h u hD1
    rw [this] at hD2; cases hD2

/-- Monotonicity in forced move count: `StallerForces G D t (m + 1) -> StallerForces G D t m`. -/
theorem stallerForces_pred {n : Nat} {G : Graph n} {D : DomSet n} {t : Bool} {m : Nat}
    (h : StallerForces G D t (m + 1)) : StallerForces G D t m := by
  have aux : ∀ {D' : DomSet n} {t' : Bool} {k : Nat},
      StallerForces G D' t' k → ∀ m', k = m' + 1 → StallerForces G D' t' m' := by
    intro D' t' k h'
    induction h' with
    | zero _ _ => intro _ hk; cases hk
    | @dom D' k' hex hrep ih =>
      intro m' hk; cases hk
      cases k' with
      | zero => exact StallerForces.zero D' true
      | succ m'' => exact StallerForces.dom hex (fun v hv => ih v hv m'' rfl)
    | @stal D' k' v hv _ ih =>
      intro m' hk; cases hk
      cases k' with
      | zero => exact StallerForces.zero D' false
      | succ m'' => exact StallerForces.stal v hv (ih m'' rfl)
  exact aux h m rfl

/-- **Continuation Principle** (Kinnersley, West, Zamani, Lemma 2.1) for `StallerForces`:
    predominating vertices (`D1 subset D2`, so white sets `W2 subset W1`) can only decrease
    what Staller can force. -/
theorem continuation_stallerForces {n : Nat} {G : Graph n} :
    ∀ {D1 D2 : DomSet n} {t : Bool} {m : Nat},
      subSet D1 D2 → StallerForces G D2 t m → StallerForces G D1 t m := by
  intro D1 D2 t m hsub hsf
  induction hsf generalizing D1 with
  | zero _ _ => exact StallerForces.zero D1 _
  | @dom D2 m hex hrep ih =>
    rcases hex with ⟨v0, hv0⟩
    refine StallerForces.dom ⟨v0, isLegal_of_subSet hsub hv0⟩ ?_
    intro v hv1
    by_cases hv2 : isLegal G D2 v = true
    · exact ih v hv2 (subSet_play hsub v)
    · have hnoop : play G D2 v = D2 := by
        funext u; unfold play
        cases hDu : D2 u with
        | true => simp
        | false =>
          cases hcu : closedNbr G v u with
          | false => simp
          | true =>
            exfalso; apply hv2
            exact (isLegal_eq_true_iff G D2 v).mpr ⟨u, hcu, hDu⟩
      have hsub1 : subSet (play G D1 v) D2 := by
        rw [← hnoop]; exact subSet_play hsub v
      have hsub2 : subSet (play G D1 v) (play G D2 v0) :=
        fun u hu => (Bool.or_eq_true _ _).mpr (Or.inl (hsub1 u hu))
      exact ih v0 hv0 hsub2
  | @stal D2 m v hv hnext ih =>
    exact StallerForces.stal v (isLegal_of_subSet hsub hv) (ih (subSet_play hsub v))

/-- Predominated-edge-drop: if `G1` and `G2` have identical edges incident to every vertex outside `D`
    (i.e. whenever `D u = false`, `G1.adj v u = G2.adj v u`), then `StallerForces` coincides. -/
theorem stallerForces_congr_white {n : Nat} {G1 G2 : Graph n} :
    ∀ {D : DomSet n} {t : Bool} {m : Nat},
      (∀ v u : Fin n, D u = false → G1.adj v u = G2.adj v u) →
      StallerForces G2 D t m → StallerForces G1 D t m := by
  have hleg_of : ∀ {D : DomSet n},
      (∀ v u : Fin n, D u = false → G1.adj v u = G2.adj v u) →
      ∀ v : Fin n, isLegal G1 D v = isLegal G2 D v := by
    intro D hagree v
    apply Bool.eq_iff_iff.mpr
    simp only [isLegal_eq_true_iff]
    constructor
    · rintro ⟨u, hc, hDu⟩
      refine ⟨u, ?_, hDu⟩
      unfold closedNbr at hc ⊢; rwa [hagree v u hDu] at hc
    · rintro ⟨u, hc, hDu⟩
      refine ⟨u, ?_, hDu⟩
      unfold closedNbr at hc ⊢; rwa [← hagree v u hDu] at hc
  have hplay_of : ∀ {D : DomSet n},
      (∀ v u : Fin n, D u = false → G1.adj v u = G2.adj v u) →
      ∀ v : Fin n, play G1 D v = play G2 D v := by
    intro D hagree v
    funext u; unfold play
    cases hDu : D u with
    | true => simp
    | false => simp [closedNbr, hagree v u hDu]
  intro D t m hagree hsf
  induction hsf with
  | zero D' t' => exact StallerForces.zero D' t'
  | @dom D' m hex hrep ih =>
    rcases hex with ⟨v0, hv0⟩
    refine StallerForces.dom ⟨v0, (hleg_of hagree v0).symm ▸ hv0⟩ ?_
    intro v hv1
    have hv2 : isLegal G2 D' v = true := (hleg_of hagree v) ▸ hv1
    rw [hplay_of hagree v]
    refine ih v hv2 ?_
    intro a b hDb
    apply hagree a b
    cases h0 : D' b with
    | false => rfl
    | true =>
      have h1 : play G2 D' v b = true := (Bool.or_eq_true _ _).mpr (Or.inl h0)
      rw [h1] at hDb; cases hDb
  | @stal D' m v hv hnext ih =>
    refine StallerForces.stal v ((hleg_of hagree v).symm ▸ hv) ?_
    rw [hplay_of hagree v]
    refine ih ?_
    intro a b hDb
    apply hagree a b
    cases h0 : D' b with
    | false => rfl
    | true =>
      have h1 : play G2 D' v b = true := (Bool.or_eq_true _ _).mpr (Or.inl h0)
      rw [h1] at hDb; cases hDb

/-! ## Robust Single-Copy Strategy and Disjoint-Sum Lower Bound -/

/-- A robust lower-bound invariant:
    - `R D 0` holds unconditionally.
    - From `R D (m + 1)`:
      1. Staller has a legal move `u` leaving `R (play G D u) m` (supports Staller-start and extra turns).
      2. For every legal move `v` by Dominator, either `m = 0` or Staller has a legal reply `u`
         leaving `R (play G (play G D v) u) (m - 1)`. -/
def Robust {n : Nat} (G : Graph n) (R : DomSet n → Nat → Prop) : Prop :=
  (∀ D, R D 0) ∧
  (∀ D m, R D (m + 1) →
    (∃ u : Fin n, isLegal G D u = true ∧ R (play G D u) m) ∧
    (∀ v : Fin n, isLegal G D v = true →
      m = 0 ∨ ∃ u : Fin n, isLegal G (play G D v) u = true ∧
        R (play G (play G D v) u) (m - 1)))

/-- Graph automorphism action preserves `isLegal`, `play`, and `Robust`. -/
structure GraphAut {n : Nat} (G : Graph n) where
  f : Fin n → Fin n
  inv : Fin n → Fin n
  left_inv : ∀ x, inv (f x) = x
  right_inv : ∀ x, f (inv x) = x
  map_adj : ∀ u v, G.adj (f u) (f v) = G.adj u v

def actSet {n : Nat} {G : Graph n} (σ : GraphAut G) (D : DomSet n) : DomSet n :=
  fun u => D (σ.inv u)

theorem actSet_closedNbr {n : Nat} {G : Graph n} (σ : GraphAut G) (v u : Fin n) :
    closedNbr G (σ.f v) (σ.f u) = closedNbr G v u := by
  unfold closedNbr
  rw [σ.map_adj]
  have heq : (σ.f u == σ.f v) = (u == v) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq]
    exact ⟨fun h => by have := congrArg σ.inv h; rwa [σ.left_inv, σ.left_inv] at this,
           congrArg σ.f⟩
  rw [heq]

theorem actSet_play {n : Nat} {G : Graph n} (σ : GraphAut G) (D : DomSet n) (v : Fin n) :
    actSet σ (play G D v) = play G (actSet σ D) (σ.f v) := by
  funext u
  unfold actSet play
  have hc : closedNbr G v (σ.inv u) = closedNbr G (σ.f v) u := by
    have := actSet_closedNbr σ v (σ.inv u)
    rw [σ.right_inv] at this
    exact this.symm
  rw [hc]

theorem actSet_isLegal {n : Nat} {G : Graph n} (σ : GraphAut G) (D : DomSet n) (v : Fin n) :
    isLegal G (actSet σ D) (σ.f v) = isLegal G D v := by
  apply Bool.eq_iff_iff.mpr
  simp only [isLegal_eq_true_iff]
  constructor
  · rintro ⟨u, hc, hD⟩
    refine ⟨σ.inv u, ?_, hD⟩
    have := actSet_closedNbr σ v (σ.inv u)
    rw [σ.right_inv] at this
    rwa [this] at hc
  · rintro ⟨u, hc, hD⟩
    refine ⟨σ.f u, ?_, ?_⟩
    · rwa [actSet_closedNbr]
    · unfold actSet; rwa [σ.left_inv]

/-- `t` disjoint copies of `G` on `Fin (t * n)`. -/
def disjointSum {n : Nat} (t : Nat) (G : Graph n) : Graph (t * n) where
  adj a b :=
    if h : n = 0 then false
    else
      if a.val / n == b.val / n then
        G.adj ⟨a.val % n, Nat.mod_lt _ (Nat.pos_of_ne_zero h)⟩
              ⟨b.val % n, Nat.mod_lt _ (Nat.pos_of_ne_zero h)⟩
      else false
  symm a b := by
    by_cases h : n = 0
    · simp [h]
    · simp only [h, ↓reduceDIte]
      by_cases he : a.val / n = b.val / n
      · simp [he, G.symm]
      · have hne : b.val / n ≠ a.val / n := Ne.symm he
        simp [he, hne]
  loopless a := by
    by_cases h : n = 0
    · simp [h]
    · simp [h, G.loopless]

def pack {n t : Nat} (j : Fin t) (u : Fin n) : Fin (t * n) :=
  ⟨j.val * n + u.val, by
    have h1 : (j.val + 1) * n ≤ t * n := Nat.mul_le_mul_right n j.isLt
    rw [Nat.add_mul, Nat.one_mul] at h1
    omega⟩

theorem pack_div {n t : Nat} (hn : 0 < n) (j : Fin t) (u : Fin n) :
    (pack j u).val / n = j.val := by
  unfold pack; dsimp
  rw [Nat.mul_comm j.val n, Nat.mul_add_div hn, Nat.div_eq_of_lt u.isLt, Nat.add_zero]

theorem pack_mod {n t : Nat} (j : Fin t) (u : Fin n) :
    (pack j u).val % n = u.val := by
  unfold pack; dsimp
  rw [Nat.mul_comm j.val n, Nat.mul_add_mod, Nat.mod_eq_of_lt u.isLt]

theorem div_lt_of_mul {n t : Nat} (hn : 0 < n) (a : Fin (t * n)) : a.val / n < t := by
  exact (Nat.div_lt_iff_lt_mul hn).mpr a.isLt

def sliceSet {n t : Nat} (D : DomSet (t * n)) (j : Fin t) : DomSet n :=
  fun u => D (pack j u)

theorem pack_copy_mod {n t : Nat} (hn : 0 < n) (a : Fin (t * n)) :
    pack ⟨a.val / n, div_lt_of_mul hn a⟩ ⟨a.val % n, Nat.mod_lt _ hn⟩ = a := by
  apply Fin.ext
  unfold pack; dsimp
  rw [Nat.mul_comm (a.val / n) n]
  exact Nat.div_add_mod a.val n

theorem closedNbr_disjointSum_same {n t : Nat} {G : Graph n} (hn : 0 < n)
    (j : Fin t) (v u : Fin n) :
    closedNbr (disjointSum t G) (pack j v) (pack j u) = closedNbr G v u := by
  unfold closedNbr disjointSum
  have hne : n ≠ 0 := Nat.ne_of_gt hn
  simp only [hne, ↓reduceDIte, pack_div hn, beq_self_eq_true, ↓reduceIte, pack_mod]
  have heq : (pack j u == pack j v) = (u == v) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq]
    constructor
    · intro h
      have hv := congrArg Fin.val h
      unfold pack at hv; dsimp at hv
      exact Fin.ext (by omega)
    · intro h; rw [h]
  rw [heq]

theorem closedNbr_disjointSum_diff {n t : Nat} {G : Graph n} (hn : 0 < n)
    {j j' : Fin t} (hneq : j ≠ j') (v u : Fin n) :
    closedNbr (disjointSum t G) (pack j v) (pack j' u) = false := by
  unfold closedNbr disjointSum
  have hne : n ≠ 0 := Nat.ne_of_gt hn
  have hd : j.val ≠ j'.val := fun h => hneq (Fin.ext h)
  have hb : (j.val == j'.val) = false := by
    cases h : (j.val == j'.val)
    · rfl
    · exact absurd (beq_iff_eq.mp h) hd
  have hpb : (pack j' u == pack j v) = false := by
    cases h : (pack j' u == pack j v)
    · rfl
    · exfalso
      have := congrArg (fun x : Fin (t * n) => x.val / n) (beq_iff_eq.mp h)
      rw [pack_div hn, pack_div hn] at this
      exact hd this.symm
  simp only [hne, ↓reduceDIte, pack_div hn, hb, hpb, Bool.false_or, Bool.false_eq_true, ↓reduceIte]

theorem sliceSet_play_same {n t : Nat} {G : Graph n} (hn : 0 < n)
    (D : DomSet (t * n)) (j : Fin t) (v : Fin n) :
    sliceSet (play (disjointSum t G) D (pack j v)) j = play G (sliceSet D j) v := by
  funext u
  unfold sliceSet play
  rw [closedNbr_disjointSum_same hn]

theorem sliceSet_play_diff {n t : Nat} {G : Graph n} (hn : 0 < n)
    (D : DomSet (t * n)) {j j' : Fin t} (hneq : j ≠ j') (v : Fin n) :
    sliceSet (play (disjointSum t G) D (pack j v)) j' = sliceSet D j' := by
  funext u
  unfold sliceSet play
  rw [closedNbr_disjointSum_diff hn hneq]
  simp

theorem isLegal_pack {n t : Nat} {G : Graph n} (hn : 0 < n)
    (D : DomSet (t * n)) (j : Fin t) (v : Fin n) :
    isLegal (disjointSum t G) D (pack j v) = isLegal G (sliceSet D j) v := by
  apply Bool.eq_iff_iff.mpr
  simp only [isLegal_eq_true_iff]
  constructor
  · rintro ⟨a, hc, hDa⟩
    let j' : Fin t := ⟨a.val / n, div_lt_of_mul hn a⟩
    let u : Fin n := ⟨a.val % n, Nat.mod_lt _ hn⟩
    have ha : pack j' u = a := pack_copy_mod hn a
    rw [← ha] at hc hDa
    by_cases he : j = j'
    · subst he
      rw [closedNbr_disjointSum_same hn] at hc
      exact ⟨u, hc, hDa⟩
    · rw [closedNbr_disjointSum_diff hn he] at hc; cases hc
  · rintro ⟨u, hc, hDu⟩
    exact ⟨pack j u, by rw [closedNbr_disjointSum_same hn]; exact hc, hDu⟩

def sumBudgets {t : Nat} (m : Fin t → Nat) : Nat :=
  ((List.finRange t).map m).sum

def updateAt {t : Nat} (m : Fin t → Nat) (j : Fin t) (val : Nat) : Fin t → Nat :=
  fun j' => if j' = j then val else m j'

theorem sumBudgets_update_aux {t : Nat} (xs : List (Fin t)) (hnd : xs.Nodup)
    (m : Fin t → Nat) (j : Fin t) (val : Nat) (hmem : j ∈ xs) :
    (xs.map (updateAt m j val)).sum + m j = (xs.map m).sum + val := by
  induction xs with
  | nil => cases hmem
  | cons a as ih =>
    have ⟨ha, hnd'⟩ := List.nodup_cons.mp hnd
    cases List.mem_cons.mp hmem with
    | inl h =>
      rw [← h] at ha
      have hmap : as.map (updateAt m j val) = as.map m := by
        apply List.map_congr_left
        intro b hb
        unfold updateAt
        have : b ≠ j := fun he => ha (he ▸ hb)
        simp [this]
      rw [h] at hmap ⊢
      simp only [List.map_cons, List.sum_cons, updateAt, ↓reduceIte, hmap]
      omega
    | inr h =>
      have hne : a ≠ j := fun he => ha (he ▸ h)
      simp only [List.map_cons, List.sum_cons, updateAt, hne, ↓reduceIte]
      have := ih hnd' h
      omega

theorem sumBudgets_update {t : Nat} (m : Fin t → Nat) (j : Fin t) (val : Nat) :
    sumBudgets (updateAt m j val) + m j = sumBudgets m + val :=
  sumBudgets_update_aux (List.finRange t) (List.nodup_finRange t) m j val (List.mem_finRange j)

theorem exists_pos_of_sum_pos {t : Nat} (m : Fin t → Nat) (h : 0 < sumBudgets m) :
    ∃ j : Fin t, 0 < m j := by
  unfold sumBudgets at h
  have aux : ∀ xs : List (Fin t), 0 < (xs.map m).sum → ∃ j : Fin t, 0 < m j := by
    intro xs; induction xs with
    | nil => intro hh; simp at hh
    | cons a as ih =>
      intro hh; simp only [List.map_cons, List.sum_cons] at hh
      by_cases ha : 0 < m a
      · exact ⟨a, ha⟩
      · exact ih (by omega)
  exact aux (List.finRange t) h

/-- **Disjoint-Sum Lower Bound**: `t` disjoint copies each satisfying `Robust G R` with budget `m j`
    force at least `sumBudgets m` moves for either starter. -/
theorem robust_sum_aux {n t : Nat} {G : Graph n} {R : DomSet n → Nat → Prop}
    (hn : 0 < n) (hR : Robust G R) :
    ∀ (S : Nat) (D : DomSet (t * n)) (m : Fin t → Nat) (turn : Bool),
      sumBudgets m = S →
      (∀ j : Fin t, R (sliceSet D j) (m j)) →
      StallerForces (disjointSum t G) D turn S := by
  intro S
  induction S using Nat.strongRecOn with
  | ind S ih =>
    intro D m turn hsum hinv
    cases S with
    | zero => exact StallerForces.zero D turn
    | succ S' =>
      cases turn with
      | false =>
        -- Staller picks any copy `j` with `m j >= 1` and plays its free move!
        obtain ⟨j, hj⟩ := exists_pos_of_sum_pos m (by omega)
        have hm_eq : m j = (m j - 1) + 1 := by omega
        obtain ⟨⟨u, hu_leg, hu_R⟩, _⟩ := hR.2 (sliceSet D j) (m j - 1) (hm_eq ▸ hinv j)
        refine StallerForces.stal (pack j u) (by rw [isLegal_pack hn]; exact hu_leg) ?_
        let m' := updateAt m j (m j - 1)
        have hsum' : sumBudgets m' = S' := by
          have := sumBudgets_update m j (m j - 1)
          change sumBudgets (updateAt m j (m j - 1)) = S'
          omega
        refine ih S' (by omega) (play (disjointSum t G) D (pack j u)) m' true hsum' ?_
        intro j'
        by_cases he : j' = j
        · subst he
          rw [sliceSet_play_same hn]
          simp [m', updateAt, hu_R]
        · rw [sliceSet_play_diff hn D (Ne.symm he)]
          simp [m', updateAt, he, hinv j']
      | true =>
        -- First witness some legal move exists (from any copy with `m j >= 1`).
        obtain ⟨j0, hj0⟩ := exists_pos_of_sum_pos m (by omega)
        have hm0_eq : m j0 = (m j0 - 1) + 1 := by omega
        obtain ⟨⟨u0, hu0_leg, _⟩, _⟩ := hR.2 (sliceSet D j0) (m j0 - 1) (hm0_eq ▸ hinv j0)
        refine StallerForces.dom ⟨pack j0 u0, by rw [isLegal_pack hn]; exact hu0_leg⟩ ?_
        intro a ha_leg
        let j : Fin t := ⟨a.val / n, div_lt_of_mul hn a⟩
        let v : Fin n := ⟨a.val % n, Nat.mod_lt _ hn⟩
        have ha : pack j v = a := pack_copy_mod hn a
        rw [← ha] at ha_leg ⊢
        have hv_leg : isLegal G (sliceSet D j) v = true := by
          rwa [isLegal_pack hn] at ha_leg
        let D1 := play (disjointSum t G) D (pack j v)
        cases hmj : m j with
        | zero =>
          -- Dominator played on a copy with budget 0; Staller uses her free move on `j0`!
          have hne0 : j0 ≠ j := fun he => by rw [he, hmj] at hj0; omega
          have hinv1_j0 : R (sliceSet D1 j0) (m j0) := by
            rw [sliceSet_play_diff hn D (Ne.symm hne0)]
            exact hinv j0
          obtain ⟨⟨u, hu_leg, hu_R⟩, _⟩ := hR.2 (sliceSet D1 j0) (m j0 - 1) (hm0_eq ▸ hinv1_j0)
          cases S' with
          | zero => exact StallerForces.zero D1 false
          | succ S'' =>
            refine StallerForces.stal (pack j0 u) (by rw [isLegal_pack hn]; exact hu_leg) ?_
            let m' := updateAt m j0 (m j0 - 1)
            have hsum' : sumBudgets m' = S'' + 1 := by
              have := sumBudgets_update m j0 (m j0 - 1)
              change sumBudgets (updateAt m j0 (m j0 - 1)) = S'' + 1
              omega
            -- We even force `S'' + 1 >= S''` moves!
            have hsf := ih (S'' + 1) (by omega) (play (disjointSum t G) D1 (pack j0 u)) m' true hsum' ?_
            · exact stallerForces_pred hsf
            · intro j'
              by_cases he : j' = j0
              · subst he; rw [sliceSet_play_same hn]; simp [m', updateAt, hu_R]
              · rw [sliceSet_play_diff hn D1 (Ne.symm he)]
                simp only [m', updateAt, he, ↓reduceIte]
                by_cases hej : j' = j
                · subst hej; rw [hmj]; exact hR.1 _
                · rw [sliceSet_play_diff hn D (Ne.symm hej)]; exact hinv j'
        | succ m'j =>
          obtain ⟨_, hrep⟩ := hR.2 (sliceSet D j) m'j (hmj ▸ hinv j)
          rcases hrep v hv_leg with hm0 | ⟨u, hu_leg, hu_R⟩
          · -- `m j = 1`, drops to `0`, remaining budget is `S'`.
            subst hm0
            let m' := updateAt m j 0
            have hsum' : sumBudgets m' = S' := by
              have := sumBudgets_update m j 0
              change sumBudgets (updateAt m j 0) = S'
              omega
            refine ih S' (by omega) D1 m' false hsum' ?_
            intro j'
            by_cases he : j' = j
            · subst he; simp [m', updateAt, hR.1]
            · rw [sliceSet_play_diff hn D (Ne.symm he)]; simp [m', updateAt, he, hinv j']
          · -- `m j = m'j + 1 >= 2`, Staller replies `u` on copy `j`, drops budget by `2`!
            cases m'j with
            | zero =>
              let m' := updateAt m j 0
              have hsum' : sumBudgets m' = S' := by
                have := sumBudgets_update m j 0
                change sumBudgets (updateAt m j 0) = S'
                omega
              refine ih S' (by omega) D1 m' false hsum' ?_
              intro j'
              by_cases he : j' = j
              · subst he; simp [m', updateAt, hR.1]
              · rw [sliceSet_play_diff hn D (Ne.symm he)]; simp [m', updateAt, he, hinv j']
            | succ m''j =>
              cases S' with
              | zero => exact StallerForces.zero D1 false
              | succ S'' =>
                refine StallerForces.stal (pack j u)
                  (by rw [isLegal_pack hn]; rwa [sliceSet_play_same hn]) ?_
                let m' := updateAt m j m''j
                have hsum' : sumBudgets m' = S'' := by
                  have := sumBudgets_update m j m''j
                  change sumBudgets (updateAt m j m''j) = S''
                  omega
                refine ih S'' (by omega) (play (disjointSum t G) D1 (pack j u)) m' true hsum' ?_
                intro j'
                by_cases he : j' = j
                · subst he
                  rw [sliceSet_play_same hn, sliceSet_play_same hn]
                  simpa [m', updateAt] using hu_R
                · rw [sliceSet_play_diff hn D1 (Ne.symm he), sliceSet_play_diff hn D (Ne.symm he)]
                  simp [m', updateAt, he, hinv j']

theorem sumBudgets_const {t : Nat} (b : Nat) :
    sumBudgets (fun _ : Fin t => b) = t * b := by
  unfold sumBudgets
  have haux : ∀ (xs : List (Fin t)), (xs.map (fun _ => b)).sum = xs.length * b := by
    intro xs; induction xs with
    | nil => simp
    | cons _ xs ih => simp [ih, Nat.add_mul, Nat.add_comm]
  rw [haux, List.length_finRange]

theorem robust_sum_const {n t b : Nat} {G : Graph n} {R : DomSet n → Nat → Prop}
    (hn : 0 < n) (hR : Robust G R) (D : DomSet (t * n))
    (hinit : ∀ j : Fin t, R (sliceSet D j) b) :
    StallerForces (disjointSum t G) D true (t * b) := by
  exact robust_sum_aux hn hR (t * b) D (fun _ => b) true (sumBudgets_const b) hinit

end DomGame

module

public import DomGame.Defs

/-!
# 13-Vertex Graph `H` and Disconnected `7/13` Infinite Counterexample Family

`H` consists of two 5-cycles `(0, 5, 10, 3, 8)` and `(1, 6, 11, 4, 9)` joined by the three
length-2 paths `0-12-1`, `10-2-11`, and `2-7-12`.
We verify the 9-row robust Staller strategy by kernel reduction (`decide`, pure kernel checking),
using the Klein-4 automorphism group of `H`.
This yields `gamma_g(H ⊔ H) >= 14 > 13 = ceil(26 / 2)` and `gamma_g(k · H) >= 7k` for all `k >= 1`.
-/

@[expose] public section

namespace DomGame

/-- Closed-neighborhood bitmasks for `H` on `Fin 13`. -/
def nbrMask13 (v : Fin 13) : Nat :=
  match v.val with
  | 0 => 4385
  | 1 => 4674
  | 2 => 3204
  | 3 => 1288
  | 4 => 2576
  | 5 => 1057
  | 6 => 2114
  | 7 => 4228
  | 8 => 265
  | 9 => 530
  | 10 => 1068
  | 11 => 2132
  | _ => 4227

/-- The 13-vertex minimum-degree-2 graph `H`. -/
def H13 : Graph 13 where
  adj u v := (u != v) && (nbrMask13 u).testBit v.val
  symm u v := by revert u v; decide
  loopless v := by revert v; decide

theorem H13_minDegTwo : MinDegTwo H13 := by
  intro v; revert v; decide

theorem H13_closedNbr_eq (v u : Fin 13) :
    closedNbr H13 v u = (nbrMask13 v).testBit u.val := by
  revert v u; decide

/-- The Klein-4 automorphism group of `H` (each element is an involution). -/
def autFun (g : Fin 4) (v : Fin 13) : Fin 13 :=
  match g.val, v.val with
  | 1, 0 => 1 | 1, 1 => 0 | 1, 3 => 4 | 1, 4 => 3 | 1, 5 => 6 | 1, 6 => 5
  | 1, 8 => 9 | 1, 9 => 8 | 1, 10 => 11 | 1, 11 => 10
  | 2, 0 => 10 | 2, 1 => 11 | 2, 2 => 12 | 2, 3 => 8 | 2, 4 => 9
  | 2, 8 => 3 | 2, 9 => 4 | 2, 10 => 0 | 2, 11 => 1 | 2, 12 => 2
  | 3, 0 => 11 | 3, 1 => 10 | 3, 2 => 12 | 3, 3 => 9 | 3, 4 => 8 | 3, 5 => 6 | 3, 6 => 5
  | 3, 8 => 4 | 3, 9 => 3 | 3, 10 => 1 | 3, 11 => 0 | 3, 12 => 2
  | _, _ => v

def H13Aut (g : Fin 4) : GraphAut H13 where
  f := autFun g
  inv := autFun g
  left_inv x := by revert g x; decide
  right_inv x := by revert g x; decide
  map_adj u v := by revert g u v; decide

/-- Group multiplication on `Fin 4` (Klein-4 is XOR). -/
def autMul (g1 g2 : Fin 4) : Fin 4 :=
  ⟨(g1.val ^^^ g2.val) % 4, Nat.mod_lt _ (by omega)⟩

theorem autMul_comm (g1 g2 : Fin 4) : autMul g1 g2 = autMul g2 g1 := by
  revert g1 g2; decide

theorem autFun_comp (g1 g2 : Fin 4) (v : Fin 13) :
    autFun g1 (autFun g2 v) = autFun (autMul g1 g2) v := by
  revert g1 g2 v; decide

theorem lt_two_pow_of_lt_8192 {x i : Nat} (hx : x < 8192) (hi : ¬ i < 13) : x < 2 ^ i :=
  Nat.lt_of_lt_of_le hx (Nat.le_trans (by decide : 8192 ≤ 2 ^ 13) (Nat.pow_le_pow_right (by decide) (by omega)))

/-- Bitmask representation of white sets (`w < 8192`). -/
def fullMask13 : Nat := 8191

def whiteMask (D : DomSet 13) : Nat :=
  (List.finRange 13).foldl (fun acc u => if D u then acc else acc ||| (1 <<< u.val)) 0

theorem foldl_or_testBit (xs : List (Fin 13)) (hnd : xs.Nodup) (D : DomSet 13)
    (acc : Nat) (u : Fin 13) :
    (xs.foldl (fun a v => if D v then a else a ||| (1 <<< v.val)) acc).testBit u.val =
      (acc.testBit u.val || (decide (u ∈ xs) && !D u)) := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    have ⟨hx, hnd'⟩ := List.nodup_cons.mp hnd
    simp only [List.foldl_cons]
    rw [ih hnd']
    cases hDx : D x with
    | true =>
      simp only [↓reduceIte]
      by_cases he : u = x
      · subst he; simp [hDx, hx]
      · simp [he]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.testBit_or, Nat.testBit_shiftLeft]
      by_cases he : u = x
      · subst he
        have hlt : ¬ (u.val < u.val) := Nat.lt_irrefl _
        simp [hDx, hx]
      · have hne : x.val ≠ u.val := fun h => he (Fin.ext h.symm)
        by_cases hl : u.val < x.val
        · have hnot : ¬ (x.val ≤ u.val) := by omega
          simp [he, hnot]
        · have hle : x.val ≤ u.val := by omega
          have hf : (1 : Nat).testBit (u.val - x.val) = false := by
            apply Nat.testBit_lt_two_pow
            have hd : 1 ≤ u.val - x.val := by omega
            exact Nat.lt_of_lt_of_le (by decide : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by decide) hd)
          simp [he, hle, hf]

theorem whiteMask_testBit (D : DomSet 13) (u : Fin 13) :
    (whiteMask D).testBit u.val = !D u := by
  unfold whiteMask
  rw [foldl_or_testBit (List.finRange 13) (List.nodup_finRange 13) D 0 u]
  simp [List.mem_finRange]

theorem foldl_or_lt (xs : List (Fin 13)) (D : DomSet 13) (acc : Nat) (hacc : acc < 8192) :
    xs.foldl (fun a v => if D v then a else a ||| (1 <<< v.val)) acc < 8192 := by
  induction xs generalizing acc with
  | nil => exact hacc
  | cons x xs ih =>
    simp only [List.foldl_cons]
    apply ih
    cases D x with
    | true => exact hacc
    | false =>
      have hsh : (1 <<< x.val) < 8192 := by revert x; decide
      exact Nat.or_lt_two_pow (n := 13) hacc hsh

theorem whiteMask_lt (D : DomSet 13) : whiteMask D < 8192 :=
  foldl_or_lt (List.finRange 13) D 0 (by decide)

theorem whiteMask_eq_zero_iff (D : DomSet 13) :
    whiteMask D = 0 ↔ ∀ u : Fin 13, D u = true := by
  constructor
  · intro hz u
    have h := whiteMask_testBit D u
    rw [hz] at h
    simp only [Nat.zero_testBit] at h
    exact Bool.not_eq_false' _ |>.mp h.symm
  · intro hall
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.zero_testBit]
    by_cases hi : i < 13
    · have h := whiteMask_testBit D ⟨i, hi⟩
      rw [hall ⟨i, hi⟩] at h
      exact h
    · exact Nat.testBit_lt_two_pow (lt_two_pow_of_lt_8192 (whiteMask_lt D) hi)

def isLegalMask (w : Nat) (v : Fin 13) : Bool :=
  (w &&& nbrMask13 v) != 0

def playMask (w : Nat) (v : Fin 13) : Nat :=
  w &&& (fullMask13 ^^^ nbrMask13 v)

theorem nbrMask13_lt (v : Fin 13) : nbrMask13 v < 8192 := by
  revert v; decide

theorem fullMask13_xor_testBit (m : Nat) (_hm : m < 8192) (i : Nat) (hi : i < 13) :
    (fullMask13 ^^^ m).testBit i = !m.testBit i := by
  rw [Nat.testBit_xor]
  have hf : fullMask13.testBit i = true := by
    have : ∀ j : Fin 13, fullMask13.testBit j.val = true := by decide
    exact this ⟨i, hi⟩
  rw [hf]
  cases m.testBit i <;> rfl

theorem playMask_testBit (w : Nat) (_hw : w < 8192) (v u : Fin 13) :
    (playMask w v).testBit u.val = (w.testBit u.val && !(nbrMask13 v).testBit u.val) := by
  unfold playMask
  rw [Nat.testBit_and, fullMask13_xor_testBit (nbrMask13 v) (nbrMask13_lt v) u.val u.isLt]

theorem playMask_lt (w : Nat) (hw : w < 8192) (v : Fin 13) :
    playMask w v < 8192 := by
  unfold playMask
  exact Nat.lt_of_le_of_lt (Nat.and_le_left) hw

theorem whiteMask_play (D : DomSet 13) (v : Fin 13) :
    whiteMask (play H13 D v) = playMask (whiteMask D) v := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 13
  · rw [whiteMask_testBit (play H13 D v) ⟨i, hi⟩,
        playMask_testBit _ (whiteMask_lt D) v ⟨i, hi⟩,
        whiteMask_testBit D ⟨i, hi⟩]
    unfold play
    rw [H13_closedNbr_eq]
    cases D ⟨i, hi⟩ <;> cases (nbrMask13 v).testBit i <;> rfl
  · rw [Nat.testBit_lt_two_pow (lt_two_pow_of_lt_8192 (whiteMask_lt (play H13 D v)) hi),
        Nat.testBit_lt_two_pow (lt_two_pow_of_lt_8192 (playMask_lt (whiteMask D) (whiteMask_lt D) v) hi)]

theorem isLegalMask_eq_isLegal (D : DomSet 13) (v : Fin 13) :
    isLegalMask (whiteMask D) v = isLegal H13 D v := by
  apply Bool.eq_iff_iff.mpr
  rw [isLegal_eq_true_iff]
  unfold isLegalMask
  rw [bne_iff_ne]
  constructor
  · intro hne
    have hex : ∃ i, (whiteMask D &&& nbrMask13 v).testBit i = true := by
      apply Classical.byContradiction
      intro hall
      apply hne
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.zero_testBit]
      cases hb : (whiteMask D &&& nbrMask13 v).testBit i with
      | false => rfl
      | true => exact absurd ⟨i, hb⟩ hall
    rcases hex with ⟨i, hi⟩
    rw [Nat.testBit_and, Bool.and_eq_true] at hi
    have hlt : i < 13 := by
      apply Classical.byContradiction
      intro hge
      have := Nat.testBit_lt_two_pow (lt_two_pow_of_lt_8192 (nbrMask13_lt v) hge)
      rw [this] at hi; cases hi.2
    refine ⟨⟨i, hlt⟩, ?_, ?_⟩
    · rw [H13_closedNbr_eq]; exact hi.2
    · have h1 := whiteMask_testBit D ⟨i, hlt⟩
      rw [hi.1] at h1
      exact Bool.not_eq_true' _ |>.mp h1.symm
  · rintro ⟨u, hc, hDu⟩ hzero
    have h := congrArg (fun x => x.testBit u.val) hzero
    rw [Nat.testBit_and, Nat.zero_testBit, whiteMask_testBit, hDu,
        ← H13_closedNbr_eq, hc] at h
    cases h

-- Clean `permMask` via `whiteMask (actSet (H13Aut g) D)`!
def permMaskClean (g : Fin 4) (w : Nat) : Nat :=
  whiteMask (fun u => !w.testBit (autFun g u).val)

theorem permMaskClean_testBit (g : Fin 4) (w : Nat) (u : Fin 13) :
    (permMaskClean g w).testBit u.val = w.testBit (autFun g u).val := by
  unfold permMaskClean
  rw [whiteMask_testBit]
  simp

theorem whiteMask_actSet (g : Fin 4) (D : DomSet 13) :
    whiteMask (actSet (H13Aut g) D) = permMaskClean g (whiteMask D) := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 13
  · rw [whiteMask_testBit (actSet (H13Aut g) D) ⟨i, hi⟩,
        permMaskClean_testBit g _ ⟨i, hi⟩,
        whiteMask_testBit D (autFun g ⟨i, hi⟩)]
    rfl
  · rw [Nat.testBit_lt_two_pow (lt_two_pow_of_lt_8192 (whiteMask_lt (actSet (H13Aut g) D)) hi)]
    exact (Nat.testBit_lt_two_pow (lt_two_pow_of_lt_8192 (whiteMask_lt (fun u => !(whiteMask D).testBit (autFun g u).val)) hi)).symm

theorem permMaskClean_comp (g1 g2 : Fin 4) (w : Nat) (_hw : w < 8192) :
    permMaskClean g1 (permMaskClean g2 w) = permMaskClean (autMul g1 g2) w := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 13
  · rw [permMaskClean_testBit g1 _ ⟨i, hi⟩,
        permMaskClean_testBit g2 _ (autFun g1 ⟨i, hi⟩),
        permMaskClean_testBit (autMul g1 g2) _ ⟨i, hi⟩]
    rw [autFun_comp, autMul_comm]
  · unfold permMaskClean
    rw [Nat.testBit_lt_two_pow (lt_two_pow_of_lt_8192 (whiteMask_lt _) hi),
        Nat.testBit_lt_two_pow (lt_two_pow_of_lt_8192 (whiteMask_lt _) hi)]

/-- Fast `permMask` for `decide` (equivalent to `permMaskClean`). -/
def permMaskFast (g : Fin 4) (w : Nat) : Nat :=
  (List.finRange 13).foldl (fun acc u => if w.testBit (autFun g u).val then acc ||| (1 <<< u.val) else acc) 0

theorem permMaskFast_eq_clean (g : Fin 4) (w : Nat) :
    permMaskFast g w = permMaskClean g w := by
  unfold permMaskFast permMaskClean whiteMask
  congr 1
  funext acc u
  cases hb : w.testBit (autFun g u).val <;> simp [hb]

/-- The 9 core rows of the robust strategy for `H` (`(value, whiteMask, freeMove, replies)`). -/
def stratRows : List (Nat × Nat × Fin 13 × List (Fin 13)) :=
  [ (7, 8191, 7, [5, 6, 7, 8, 9, 0, 1, 2, 3, 4, 5, 6, 7]),
    (6, 3963, 2, [12, 12, 3, 2, 2, 2, 2, 0, 12, 12, 2, 2, 8]),
    (5, 891, 3, [12, 12, 0, 10, 11, 0, 1, 0, 12, 12, 3, 4, 5]),
    (4, 363, 11, [11, 12, 0, 10, 0, 0, 12, 0, 11, 1, 3, 1, 1]),
    (4, 811, 4, [4, 12, 0, 4, 1, 4, 1, 0, 4, 12, 3, 0, 1]),
    (4, 825, 1, [1, 4, 0, 1, 12, 0, 0, 0, 1, 12, 3, 1, 4]),
    (5, 1469, 4, [5, 0, 12, 4, 11, 0, 0, 2, 3, 11, 5, 7, 2]),
    (4, 1453, 11, [5, 0, 12, 11, 0, 0, 0, 2, 11, 0, 5, 2, 7]),
    (5, 5613, 1, [5, 11, 12, 1, 0, 0, 7, 1, 11, 0, 5, 1, 2]) ]

def okMask2 (w : Nat) : Bool :=
  (w != 0) && (List.finRange 13).all fun v => playMask w v != 0

def okMask3 (w : Nat) : Bool :=
  ((List.finRange 13).any fun v => isLegalMask w v && okMask2 (playMask w v)) &&
  ((List.finRange 13).all fun v =>
    !isLegalMask w v ||
    (List.finRange 13).any fun u =>
      isLegalMask (playMask w v) u && (playMask (playMask w v) u != 0))

def inTable (k w : Nat) : Bool :=
  stratRows.any fun row =>
    row.1 == k && (List.finRange 4).any fun g => permMaskFast g w == row.2.1

def okMask (k w : Nat) : Bool :=
  match k with
  | 0 => true
  | 1 => w != 0
  | 2 => okMask2 w
  | 3 => okMask3 w
  | _ => inTable k w

def checkRow (row : Nat × Nat × Fin 13 × List (Fin 13)) : Bool :=
  let k := row.1
  let w := row.2.1
  let free := row.2.2.1
  let reps := row.2.2.2
  (4 ≤ k && k ≤ 7) && (w < 8192) && (reps.length == 13) &&
  isLegalMask w free && okMask (k - 1) (playMask w free) &&
  (List.finRange 13).all fun d =>
    if isLegalMask w d then
      let r := reps.getD d.val 0
      isLegalMask (playMask w d) r && okMask (k - 2) (playMask (playMask w d) r)
    else true

theorem checkAllRows : stratRows.all checkRow = true := by decide

theorem okMask2_iff (D : DomSet 13) :
    okMask2 (whiteMask D) = true ↔
      (∃ u : Fin 13, isLegal H13 D u = true) ∧
      (∀ v : Fin 13, ∃ u : Fin 13, isLegal H13 (play H13 D v) u = true) := by
  have hex_leg : ∀ D' : DomSet 13, (whiteMask D' != 0) = true ↔ ∃ u : Fin 13, isLegal H13 D' u = true := by
    intro D'
    rw [bne_iff_ne]
    constructor
    · intro hne
      apply Classical.byContradiction
      intro hall
      apply hne
      rw [whiteMask_eq_zero_iff]
      intro u
      cases hDu : D' u with
      | true => rfl
      | false =>
        exfalso; apply hall
        exact ⟨u, (isLegal_eq_true_iff H13 D' u).mpr ⟨u, closedNbr_self H13 u, hDu⟩⟩
    · rintro ⟨u, hu⟩ hz
      rcases (isLegal_eq_true_iff H13 D' u).mp hu with ⟨x, _, hDx⟩
      rw [(whiteMask_eq_zero_iff D').mp hz x] at hDx; cases hDx
  unfold okMask2
  rw [Bool.and_eq_true, List.all_eq_true]
  constructor
  · rintro ⟨hw, hall⟩
    refine ⟨(hex_leg D).mp hw, fun v => ?_⟩
    have hv := hall v (List.mem_finRange v)
    rw [← whiteMask_play] at hv
    exact (hex_leg (play H13 D v)).mp hv
  · rintro ⟨hex, hall⟩
    refine ⟨(hex_leg D).mpr hex, fun v _ => ?_⟩
    rw [← whiteMask_play]
    exact (hex_leg (play H13 D v)).mpr (hall v)

theorem okMask3_iff (D : DomSet 13) :
    okMask3 (whiteMask D) = true ↔
      (∃ u : Fin 13, isLegal H13 D u = true ∧ okMask2 (whiteMask (play H13 D u)) = true) ∧
      (∀ v : Fin 13, isLegal H13 D v = true →
        ∃ u : Fin 13, isLegal H13 (play H13 D v) u = true ∧
          (whiteMask (play H13 (play H13 D v) u) != 0) = true) := by
  unfold okMask3
  rw [Bool.and_eq_true, List.any_eq_true, List.all_eq_true]
  constructor
  · rintro ⟨⟨u, _, hu⟩, hall⟩
    rw [Bool.and_eq_true, isLegalMask_eq_isLegal, ← whiteMask_play] at hu
    refine ⟨⟨u, hu⟩, fun v hv => ?_⟩
    have h1 := hall v (List.mem_finRange v)
    rw [isLegalMask_eq_isLegal, hv] at h1
    simp only [Bool.not_true, Bool.false_or, List.any_eq_true] at h1
    rcases h1 with ⟨r, _, hr⟩
    rw [Bool.and_eq_true, ← whiteMask_play, isLegalMask_eq_isLegal, ← whiteMask_play] at hr
    exact ⟨r, hr⟩
  · rintro ⟨⟨u, hu⟩, hall⟩
    refine ⟨⟨u, List.mem_finRange u, ?_⟩, fun v _ => ?_⟩
    · rw [Bool.and_eq_true, isLegalMask_eq_isLegal, ← whiteMask_play]; exact hu
    · cases hv : isLegal H13 D v with
      | false => rw [isLegalMask_eq_isLegal, hv]; simp
      | true =>
        rw [isLegalMask_eq_isLegal, hv]
        simp only [Bool.not_true, Bool.false_or, List.any_eq_true]
        rcases hall v hv with ⟨r, hr⟩
        refine ⟨r, List.mem_finRange r, ?_⟩
        rw [Bool.and_eq_true, ← whiteMask_play, isLegalMask_eq_isLegal, ← whiteMask_play]
        exact hr

theorem okMask2_aut (g : Fin 4) (D : DomSet 13) :
    okMask2 (whiteMask (actSet (H13Aut g) D)) = okMask2 (whiteMask D) := by
  apply Bool.eq_iff_iff.mpr
  simp only [okMask2_iff]
  constructor
  · rintro ⟨⟨u, hu⟩, hall⟩
    refine ⟨⟨(H13Aut g).inv u, by rwa [← actSet_isLegal (H13Aut g), (H13Aut g).right_inv]⟩, fun v => ?_⟩
    rcases hall ((H13Aut g).f v) with ⟨r, hr⟩
    refine ⟨(H13Aut g).inv r, ?_⟩
    rw [← actSet_isLegal (H13Aut g), actSet_play, (H13Aut g).right_inv]
    exact hr
  · rintro ⟨⟨u, hu⟩, hall⟩
    refine ⟨⟨(H13Aut g).f u, by rwa [actSet_isLegal]⟩, fun v => ?_⟩
    rcases hall ((H13Aut g).inv v) with ⟨r, hr⟩
    refine ⟨(H13Aut g).f r, ?_⟩
    rw [← (H13Aut g).right_inv v, ← actSet_play, actSet_isLegal]
    exact hr

theorem okMask_aut (k : Nat) (g : Fin 4) (D : DomSet 13) :
    okMask k (whiteMask (actSet (H13Aut g) D)) = okMask k (whiteMask D) := by
  apply Bool.eq_iff_iff.mpr
  cases k with
  | zero => simp [okMask]
  | succ k' =>
    cases k' with
    | zero =>
      simp only [okMask, bne_iff_ne]
      constructor
      · intro hne hz
        apply hne; rw [whiteMask_eq_zero_iff] at hz ⊢
        intro u; unfold actSet; exact hz _
      · intro hne hz
        apply hne; rw [whiteMask_eq_zero_iff] at hz ⊢
        intro u
        have := hz ((H13Aut g).f u)
        unfold actSet at this; rwa [(H13Aut g).left_inv] at this
    | succ k'' =>
      cases k'' with
      | zero => exact Iff.of_eq (congrArg (· = true) (okMask2_aut g D))
      | succ k''' =>
        cases k''' with
        | zero =>
          simp only [okMask, okMask3_iff]
          constructor
          · rintro ⟨⟨u, hu, h2⟩, hall⟩
            refine ⟨⟨(H13Aut g).inv u, by rwa [← actSet_isLegal (H13Aut g), (H13Aut g).right_inv], ?_⟩, fun v hv => ?_⟩
            · rw [← okMask2_aut g (play H13 D ((H13Aut g).inv u)), actSet_play, (H13Aut g).right_inv]; exact h2
            · rcases hall ((H13Aut g).f v) (by rwa [actSet_isLegal]) with ⟨r, hr, hne⟩
              refine ⟨(H13Aut g).inv r, ?_, ?_⟩
              · rw [← actSet_isLegal (H13Aut g), actSet_play, (H13Aut g).right_inv]; exact hr
              · rw [bne_iff_ne] at hne ⊢
                intro hz; apply hne
                rw [whiteMask_eq_zero_iff] at hz ⊢
                intro x
                have hx := hz ((H13Aut g).inv x)
                have hact : play H13 (play H13 (actSet (H13Aut g) D) ((H13Aut g).f v)) r =
                    actSet (H13Aut g) (play H13 (play H13 D v) ((H13Aut g).inv r)) := by
                  rw [actSet_play, actSet_play, (H13Aut g).right_inv]
                rw [hact]; exact hx
          · rintro ⟨⟨u, hu, h2⟩, hall⟩
            refine ⟨⟨(H13Aut g).f u, by rwa [actSet_isLegal], ?_⟩, fun v hv => ?_⟩
            · rw [← actSet_play, okMask2_aut]; exact h2
            · have hv' : isLegal H13 D ((H13Aut g).inv v) = true := by
                rwa [← actSet_isLegal (H13Aut g), (H13Aut g).right_inv]
              rcases hall ((H13Aut g).inv v) hv' with ⟨r, hr, hne⟩
              refine ⟨(H13Aut g).f r, ?_, ?_⟩
              · rw [← (H13Aut g).right_inv v, ← actSet_play, actSet_isLegal]; exact hr
              · rw [bne_iff_ne] at hne ⊢
                intro hz; apply hne
                rw [whiteMask_eq_zero_iff] at hz ⊢
                intro x
                have := hz ((H13Aut g).f x)
                rw [← (H13Aut g).right_inv v, ← actSet_play, ← actSet_play] at this
                unfold actSet at this; rwa [(H13Aut g).left_inv] at this
        | succ m =>
          simp only [okMask, inTable, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
          rw [whiteMask_actSet]
          constructor
          · rintro ⟨row, hrow, hk, g', hg', hperm⟩
            refine ⟨row, hrow, hk, autMul g' g, List.mem_finRange _, ?_⟩
            rw [permMaskFast_eq_clean] at hperm ⊢
            rw [permMaskClean_comp g' g _ (whiteMask_lt D)] at hperm
            exact hperm
          · rintro ⟨row, hrow, hk, g', hg', hperm⟩
            refine ⟨row, hrow, hk, autMul g' g, List.mem_finRange _, ?_⟩
            rw [permMaskFast_eq_clean] at hperm ⊢
            rw [permMaskClean_comp (autMul g' g) g _ (whiteMask_lt D)]
            have hcancel : ∀ a b : Fin 4, autMul (autMul a b) b = a := by decide
            rw [hcancel]; exact hperm

/-- The robust invariant for `H13`. -/
def R_H (D : DomSet 13) (m : Nat) : Prop :=
  okMask m (whiteMask D) = true

theorem H13_robust : Robust H13 R_H := by
  constructor
  · intro _; rfl
  · intro D m hR
    unfold R_H at hR
    cases m with
    | zero =>
      simp only [okMask, bne_iff_ne] at hR
      constructor
      · apply Classical.byContradiction
        intro hall
        apply hR; rw [whiteMask_eq_zero_iff]
        intro u; cases hDu : D u with
        | true => rfl
        | false => exact absurd ⟨u, (isLegal_eq_true_iff H13 D u).mpr ⟨u, closedNbr_self H13 u, hDu⟩, rfl⟩ hall
      · intro _ _; left; rfl
    | succ m' =>
      cases m' with
      | zero =>
        rw [show okMask 2 (whiteMask D) = okMask2 (whiteMask D) from rfl, okMask2_iff] at hR
        constructor
        · rcases hR.1 with ⟨u, hu⟩
          refine ⟨u, hu, ?_⟩
          unfold R_H; simp only [okMask, bne_iff_ne]
          intro hz
          rcases hR.2 u with ⟨x, hx⟩
          rcases (isLegal_eq_true_iff H13 (play H13 D u) x).mp hx with ⟨y, _, hy⟩
          rw [(whiteMask_eq_zero_iff _).mp hz y] at hy; cases hy
        · intro v _; right
          rcases hR.2 v with ⟨u, hu⟩
          exact ⟨u, hu, rfl⟩
      | succ m'' =>
        cases m'' with
        | zero =>
          rw [show okMask 3 (whiteMask D) = okMask3 (whiteMask D) from rfl, okMask3_iff] at hR
          constructor
          · exact hR.1
          · intro v hv; right
            exact hR.2 v hv
        | succ k' =>
          -- `m + 1 = k' + 4`
          have htbl : inTable (k' + 4) (whiteMask D) = true := hR
          simp only [inTable, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at htbl
          rcases htbl with ⟨row, hrow_mem, hrow_k, g, _, hperm⟩
          have hchk : checkRow row = true := List.all_eq_true.mp checkAllRows row hrow_mem
          unfold checkRow at hchk
          simp only [Bool.and_eq_true] at hchk
          rcases hchk with ⟨⟨⟨⟨⟨_, _⟩, _⟩, hfree_leg⟩, hfree_ok⟩, hreps⟩
          rw [permMaskFast_eq_clean, ← whiteMask_actSet] at hperm
          -- Work on `D' = actSet (H13Aut g) D`, whose white mask equals `row.2.1`.
          let D' := actSet (H13Aut g) D
          have hD'w : whiteMask D' = row.2.1 := hperm
          have hrow_k_eq : row.1 = k' + 4 := hrow_k
          constructor
          · let u' := row.2.2.1
            have hu'_leg : isLegal H13 D' u' = true := by
              rw [← isLegalMask_eq_isLegal, hD'w]; exact hfree_leg
            refine ⟨(H13Aut g).inv u', ?_, ?_⟩
            · rw [← actSet_isLegal (H13Aut g), (H13Aut g).right_inv]; exact hu'_leg
            · unfold R_H
              have h1 : okMask (k' + 3) (whiteMask (play H13 D' u')) = true := by
                rw [whiteMask_play, hD'w, show k' + 3 = row.1 - 1 by omega]; exact hfree_ok
              have h2 : play H13 D' u' = actSet (H13Aut g) (play H13 D ((H13Aut g).inv u')) := by
                rw [actSet_play, (H13Aut g).right_inv]
              rw [h2, okMask_aut] at h1
              exact h1
          · intro v hv; right
            let v' := (H13Aut g).f v
            have hv'_leg : isLegal H13 D' v' = true := by rwa [actSet_isLegal]
            have hrep_v' := List.all_eq_true.mp hreps v' (List.mem_finRange v')
            rw [← hD'w, isLegalMask_eq_isLegal, hv'_leg] at hrep_v'
            simp only [↓reduceIte, Bool.and_eq_true] at hrep_v'
            let r' := row.2.2.2.getD v'.val 0
            have hr'_leg : isLegal H13 (play H13 D' v') r' = true := by
              rw [← isLegalMask_eq_isLegal, whiteMask_play]; exact hrep_v'.1
            have hr'_ok : okMask (k' + 2) (whiteMask (play H13 (play H13 D' v') r')) = true := by
              rw [whiteMask_play, whiteMask_play, show k' + 2 = row.1 - 2 by omega]
              exact hrep_v'.2
            refine ⟨(H13Aut g).inv r', ?_, ?_⟩
            · rw [← actSet_isLegal (H13Aut g), actSet_play, (H13Aut g).right_inv]
              exact hr'_leg
            · unfold R_H
              have h2 : play H13 (play H13 D' v') r' =
                  actSet (H13Aut g) (play H13 (play H13 D v) ((H13Aut g).inv r')) := by
                rw [actSet_play, actSet_play, (H13Aut g).right_inv]
              rw [h2, okMask_aut] at hr'_ok
              exact hr'_ok

theorem H13_init_R : R_H emptySet 7 := by
  unfold R_H; decide

theorem two_le_len_ne {α : Type} {xs : List α} {a b : α}
    (hne : a ≠ b) (ha : a ∈ xs) (hb : b ∈ xs) : 2 ≤ xs.length := by
  induction xs with
  | nil => cases ha
  | cons x xs ih =>
    cases List.mem_cons.mp ha with
    | inl hax =>
      subst hax
      cases List.mem_cons.mp hb with
      | inl hbx => exact absurd hbx.symm hne
      | inr hb' => have := List.length_pos_of_mem hb'; simp; omega
    | inr ha' =>
      cases List.mem_cons.mp hb with
      | inl hbx => have := List.length_pos_of_mem ha'; simp; omega
      | inr hb' => have := ih ha' hb'; simp; omega

/-- **Theorem (`infinite_disconnected_7_13`)**: For every `k >= 1`, `k` disjoint copies of `H`
    have `13 * k` vertices, minimum degree at least `2`, and `gamma_g >= 7 * k`. -/
theorem infinite_disconnected_7_13 (k : Nat) (hk : 1 ≤ k) :
    MinDegTwo (disjointSum k H13) ∧
    7 * k ≤ gameDominationNumber (disjointSum k H13) := by
  refine ⟨?_, ?_⟩
  · intro a
    let j : Fin k := ⟨a.val / 13, div_lt_of_mul (by omega) a⟩
    let u : Fin 13 := ⟨a.val % 13, Nat.mod_lt _ (by omega)⟩
    have ha : pack j u = a := pack_copy_mod (by omega) a
    rw [← ha]
    have hpair : ∀ x : Fin 13, ∃ u1 u2 : Fin 13, u1 ≠ u2 ∧ H13.adj x u1 = true ∧ H13.adj x u2 = true := by
      decide
    obtain ⟨u1, u2, hne, h1, h2⟩ := hpair u
    have hne' : pack j u1 ≠ pack j u2 := fun he => by
      have hv := congrArg Fin.val he; unfold pack at hv; dsimp at hv
      exact hne (Fin.ext (by omega))
    have hm1 : pack j u1 ∈ (List.finRange (k * 13)).filter (fun b => (disjointSum k H13).adj (pack j u) b) :=
      List.mem_filter.mpr ⟨List.mem_finRange _, by unfold disjointSum; simp [pack_div (by omega : 0 < 13), pack_mod, h1]⟩
    have hm2 : pack j u2 ∈ (List.finRange (k * 13)).filter (fun b => (disjointSum k H13).adj (pack j u) b) :=
      List.mem_filter.mpr ⟨List.mem_finRange _, by unfold disjointSum; simp [pack_div (by omega : 0 < 13), pack_mod, h2]⟩
    exact two_le_len_ne hne' hm1 hm2
  · have hsf : StallerForces (disjointSum k H13) emptySet true (k * 7) :=
      robust_sum_const (by omega) H13_robust emptySet (fun _ => H13_init_R)
    have hval := StallerForces_le_gameValue hsf (by omega : k * 7 ≤ k * 13)
    rw [Nat.mul_comm k 7] at hval
    exact hval

/-- **Theorem (`not_half_conjecture_min_degree_two`)**: The 26-vertex graph `H ⊔ H` has minimum
    degree at least `2` and `gamma_g(H ⊔ H) >= 14 > 13 = ceil(26 / 2)`. -/
theorem not_half_conjecture_min_degree_two :
    ∃ G : Graph 26, MinDegTwo G ∧ 14 ≤ gameDominationNumber G ∧
      ceilHalf 26 < gameDominationNumber G := by
  have ⟨hdeg, hval⟩ := infinite_disconnected_7_13 2 (by omega)
  refine ⟨disjointSum 2 H13, hdeg, hval, ?_⟩
  have hc : ceilHalf 26 = 13 := by decide
  omega

end DomGame

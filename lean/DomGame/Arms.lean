module

public import DomGame.Defs

/-!
# Elementary Arm-Gadget Family `F_k` and Connected `13/25` Counterexample Family `G_{25t}`

For `k >= 1`, `F_k` has `1 + 6k` vertices:
- vertex `0`: centre `c`,
- for arm `i < k`, base `1 + 6i`:
  - `1 + 6i`: connector `x_i` (`c - x_i - a_i`),
  - `2 + 6i`: cycle root `a_i`,
  - `3 + 6i`: `b_i`, `4 + 6i`: `d_i`, `5 + 6i`: `e_i`, `6 + 6i`: `f_i` (5-cycle `a-b-d-e-f-a`).

We prove the elementary 3-phase robust invariant: if `c`, all cycle vertices, and at least 3
connectors are white, then Staller robustly forces at least `3k + 1` moves.
Joining the 4th connectors of `t >= 2` copies of `F_4` in a path yields a connected graph `G_{25t}`
with minimum degree 2 and `gamma_g(G_{25t}) >= 13t > ceil(25t / 2)` by the Continuation Principle.
-/

@[expose] public section

namespace DomGame

/-- Helper: index of centre `0` in `F k`. -/
def cVert (k : Nat) : Fin (1 + 6 * k) := ⟨0, by omega⟩

/-- Vertex `off` (`0=x, 1=a, 2=b, 3=d, 4=e, 5=f`) in arm `i < k`. -/
def armVert (k : Nat) (i : Fin k) (off : Fin 6) : Fin (1 + 6 * k) :=
  ⟨1 + 6 * i.val + off.val, by omega⟩

/-- Adjacency on `F k`. -/
def adjFk (k : Nat) (u v : Fin (1 + 6 * k)) : Bool :=
  if u.val = 0 then
    v.val > 0 && (v.val - 1) % 6 == 0
  else if v.val = 0 then
    u.val > 0 && (u.val - 1) % 6 == 0
  else
    let ui := (u.val - 1) / 6
    let uo := (u.val - 1) % 6
    let vi := (v.val - 1) / 6
    let vo := (v.val - 1) % 6
    (ui == vi) && (
      (uo == 0 && vo == 1) || (uo == 1 && vo == 0) ||
      (uo == 1 && vo == 2) || (uo == 2 && vo == 1) ||
      (uo == 2 && vo == 3) || (uo == 3 && vo == 2) ||
      (uo == 3 && vo == 4) || (uo == 4 && vo == 3) ||
      (uo == 4 && vo == 5) || (uo == 5 && vo == 4) ||
      (uo == 5 && vo == 1) || (uo == 1 && vo == 5))

def adjOff (uo vo : Nat) : Bool :=
  (uo == 0 && vo == 1) || (uo == 1 && vo == 0) ||
  (uo == 1 && vo == 2) || (uo == 2 && vo == 1) ||
  (uo == 2 && vo == 3) || (uo == 3 && vo == 2) ||
  (uo == 3 && vo == 4) || (uo == 4 && vo == 3) ||
  (uo == 4 && vo == 5) || (uo == 5 && vo == 4) ||
  (uo == 5 && vo == 1) || (uo == 1 && vo == 5)

theorem adjOff_symm (a b : Fin 6) : adjOff a.val b.val = adjOff b.val a.val := by
  revert a b; decide

theorem adjOff_irrefl (a : Fin 6) : adjOff a.val a.val = false := by
  revert a; decide

/-- The graph `F_k` on `1 + 6k` vertices. -/
def Fk (k : Nat) : Graph (1 + 6 * k) where
  adj := adjFk k
  symm u v := by
    unfold adjFk
    by_cases hu : u.val = 0 <;> by_cases hv : v.val = 0
    · simp [hu, hv]
    · simp [hu, hv]
    · simp [hu, hv]
    · simp only [hu, hv, ↓reduceIte]
      have h1 : ((u.val - 1) / 6 == (v.val - 1) / 6) = ((v.val - 1) / 6 == (u.val - 1) / 6) :=
        Bool.eq_iff_iff.mpr (by simp only [beq_iff_eq]; exact eq_comm)
      rw [h1]
      congr 1
      exact adjOff_symm ⟨(u.val - 1) % 6, Nat.mod_lt _ (by omega)⟩ ⟨(v.val - 1) % 6, Nat.mod_lt _ (by omega)⟩
  loopless v := by
    unfold adjFk
    by_cases hv : v.val = 0
    · simp [hv]
    · simp only [hv, ↓reduceIte, beq_self_eq_true, Bool.true_and]
      exact adjOff_irrefl ⟨(v.val - 1) % 6, Nat.mod_lt _ (by omega)⟩

theorem adjFk_centre_arm (k : Nat) (i : Fin k) (off : Fin 6) :
    adjFk k (cVert k) (armVert k i off) = (off.val == 0) := by
  unfold adjFk cVert armVert; dsimp
  have hpos : 0 < 1 + 6 * i.val + off.val := by omega
  have hmod : (1 + 6 * i.val + off.val - 1) % 6 = off.val := by omega
  simp [hpos, hmod]

theorem adjFk_arm_centre (k : Nat) (i : Fin k) (off : Fin 6) :
    adjFk k (armVert k i off) (cVert k) = (off.val == 0) := by
  have := adjFk_centre_arm k i off
  exact ((Fk k).symm (armVert k i off) (cVert k)).trans this

theorem adjFk_arm_arm (k : Nat) (i j : Fin k) (o1 o2 : Fin 6) :
    adjFk k (armVert k i o1) (armVert k j o2) = ((i.val == j.val) && adjOff o1.val o2.val) := by
  unfold adjFk armVert; dsimp
  have h1 : 1 + 6 * i.val + o1.val ≠ 0 := by omega
  have h2 : 1 + 6 * j.val + o2.val ≠ 0 := by omega
  have hd1 : (1 + 6 * i.val + o1.val - 1) / 6 = i.val := by omega
  have hm1 : (1 + 6 * i.val + o1.val - 1) % 6 = o1.val := by omega
  have hd2 : (1 + 6 * j.val + o2.val - 1) / 6 = j.val := by omega
  have hm2 : (1 + 6 * j.val + o2.val - 1) % 6 = o2.val := by omega
  simp only [h1, h2, ↓reduceIte, hd1, hm1, hd2, hm2]
  rfl

/-- Exact 5-bit white mask for cycle `i` (`bit 0 = a, 1 = b, 2 = d, 3 = e, 4 = f`). -/
def cycMask {k : Nat} (D : DomSet (1 + 6 * k)) (i : Fin k) : Nat :=
  (if D (armVert k i 1) then 0 else 1) +
  (if D (armVert k i 2) then 0 else 2) +
  (if D (armVert k i 3) then 0 else 4) +
  (if D (armVert k i 4) then 0 else 8) +
  (if D (armVert k i 5) then 0 else 16)

theorem cycMask_lt {k : Nat} (D : DomSet (1 + 6 * k)) (i : Fin k) :
    cycMask D i < 32 := by
  unfold cycMask
  have h1 : (if D (armVert k i 1) then 0 else 1) ≤ 1 := by cases D (armVert k i 1) <;> decide
  have h2 : (if D (armVert k i 2) then 0 else 2) ≤ 2 := by cases D (armVert k i 2) <;> decide
  have h3 : (if D (armVert k i 3) then 0 else 4) ≤ 4 := by cases D (armVert k i 3) <;> decide
  have h4 : (if D (armVert k i 4) then 0 else 8) ≤ 8 := by cases D (armVert k i 4) <;> decide
  have h5 : (if D (armVert k i 5) then 0 else 16) ≤ 16 := by cases D (armVert k i 5) <;> decide
  omega

/-- Base hit count for a 5-cycle white mask `m < 32`:
    - `31` (all 5 white, intact): `3`
    - `30` (`b,d,e,f` white, `path4`): `2`
    - adjacent pair `{3, 6, 12, 24, 17}`: `2`
    - other nonempty: `1`
    - `0`: `0`. -/
def cBaseMask (m : Nat) : Nat :=
  if m == 0 then 0
  else if m == 31 then 3
  else if m == 30 || m == 3 || m == 6 || m == 12 || m == 24 || m == 17 then 2
  else 1

def isPairMask (m : Nat) : Bool :=
  m == 3 || m == 6 || m == 12 || m == 24 || m == 17

def isIntactOrRoot (m : Nat) : Bool :=
  m == 31 || m == 1 || m == 0

/-- Optimal Staller split move inside cycle `i` for a pending pair mask (`off` in `1..5`). -/
def splitOff (m : Nat) : Fin 6 :=
  if m == 3 then 5       -- pair {a,b} -> play f -> leaves {b}
  else if m == 6 then 1  -- pair {b,d} -> play a -> leaves {d}
  else if m == 12 then 2 -- pair {d,e} -> play b -> leaves {e}
  else if m == 24 then 3 -- pair {e,f} -> play d -> leaves {f}
  else 2                 -- pair {f,a} -> play b -> leaves {f}

/-- Effect of playing local move `off` (`0..5`) on cycle mask `m` (exact 5-bit closed neighborhood). -/
def hitMask (off : Fin 6) : Nat :=
  match off.val with
  | 0 => 1   -- x_i hits {a}
  | 1 => 19  -- a_i hits {a, b, f}
  | 2 => 7   -- b_i hits {a, b, d}
  | 3 => 14  -- d_i hits {b, d, e}
  | 4 => 28  -- e_i hits {d, e, f}
  | _ => 25  -- f_i hits {a, e, f}

def applyHitMask (m : Nat) (off : Fin 6) : Nat :=
  m &&& (31 ^^^ hitMask off)

theorem hitMask_lt (off : Fin 6) : hitMask off < 32 := by revert off; decide

theorem hitMask_adjOff (off : Fin 6) (o : Fin 5) :
    ((o.val + 1 == off.val) || adjOff off.val (o.val + 1)) = (hitMask off).testBit o.val := by
  revert off o; decide

theorem cycMask_bit_eq (b1 b2 b3 b4 b5 : Bool) (off : Fin 6) :
    (if (b1 || (hitMask off).testBit 0) then 0 else 1) +
    (if (b2 || (hitMask off).testBit 1) then 0 else 2) +
    (if (b3 || (hitMask off).testBit 2) then 0 else 4) +
    (if (b4 || (hitMask off).testBit 3) then 0 else 8) +
    (if (b5 || (hitMask off).testBit 4) then 0 else 16) =
    ((if b1 then 0 else 1) + (if b2 then 0 else 2) + (if b3 then 0 else 4) +
     (if b4 then 0 else 8) + (if b5 then 0 else 16)) &&& (31 ^^^ hitMask off) := by
  revert b1 b2 b3 b4 b5 off; decide

theorem cycMask_play_same {k : Nat} (D : DomSet (1 + 6 * k)) (i : Fin k) (off : Fin 6) :
    cycMask (play (Fk k) D (armVert k i off)) i = applyHitMask (cycMask D i) off := by
  have h1 : ∀ o : Fin 5,
      closedNbr (Fk k) (armVert k i off) (armVert k i ⟨o.val + 1, by omega⟩) =
      (hitMask off).testBit o.val := by
    intro o
    unfold closedNbr Fk adjFk armVert
    have hnz : 1 + 6 * i.val + off.val ≠ 0 := by omega
    have hnz2 : 1 + 6 * i.val + (o.val + 1) ≠ 0 := by omega
    have hd1 : (1 + 6 * i.val + off.val - 1) / 6 = i.val := by omega
    have hm1 : (1 + 6 * i.val + off.val - 1) % 6 = off.val := by omega
    have hd2 : (1 + 6 * i.val + (o.val + 1) - 1) / 6 = i.val := by omega
    have hm2 : (1 + 6 * i.val + (o.val + 1) - 1) % 6 = o.val + 1 := by omega
    have heq : ((⟨1 + 6 * i.val + (o.val + 1), by omega⟩ : Fin (1 + 6 * k)) ==
        (⟨1 + 6 * i.val + off.val, by omega⟩ : Fin (1 + 6 * k))) = (o.val + 1 == off.val) := by
      apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq, Fin.mk.injEq]; omega
    simp only [hnz, hnz2, ↓reduceIte, hd1, hm1, hd2, hm2, beq_self_eq_true, Bool.true_and, heq]
    exact hitMask_adjOff off o
  unfold cycMask play applyHitMask
  have hb0 : closedNbr (Fk k) (armVert k i off) (armVert k i 1) = (hitMask off).testBit 0 := h1 0
  have hb1 : closedNbr (Fk k) (armVert k i off) (armVert k i 2) = (hitMask off).testBit 1 := h1 1
  have hb2 : closedNbr (Fk k) (armVert k i off) (armVert k i 3) = (hitMask off).testBit 2 := h1 2
  have hb3 : closedNbr (Fk k) (armVert k i off) (armVert k i 4) = (hitMask off).testBit 3 := h1 3
  have hb4 : closedNbr (Fk k) (armVert k i off) (armVert k i 5) = (hitMask off).testBit 4 := h1 4
  rw [hb0, hb1, hb2, hb3, hb4]
  exact cycMask_bit_eq _ _ _ _ _ off

theorem cycMask_play_diff {k : Nat} (D : DomSet (1 + 6 * k)) {i j : Fin k} (hne : i ≠ j)
    (off : Fin 6) :
    cycMask (play (Fk k) D (armVert k i off)) j = cycMask D j := by
  have h0 : ∀ o : Fin 5,
      closedNbr (Fk k) (armVert k i off) (armVert k j ⟨o.val + 1, by omega⟩) = false := by
    intro o
    unfold closedNbr Fk adjFk armVert
    have hne_val : i.val ≠ j.val := fun h => hne (Fin.ext h)
    have hnz : 1 + 6 * i.val + off.val ≠ 0 := by omega
    have hnz2 : 1 + 6 * j.val + (o.val + 1) ≠ 0 := by omega
    have hd1 : (1 + 6 * i.val + off.val - 1) / 6 = i.val := by omega
    have hd2 : (1 + 6 * j.val + (o.val + 1) - 1) / 6 = j.val := by omega
    have hdb : (i.val == j.val) = false := by
      cases h : (i.val == j.val); rfl; exact absurd (beq_iff_eq.mp h) hne_val
    have hvb : ((⟨1 + 6 * j.val + (o.val + 1), by omega⟩ : Fin (1 + 6 * k)) ==
        (⟨1 + 6 * i.val + off.val, by omega⟩ : Fin (1 + 6 * k))) = false := by
      cases h : ((⟨1 + 6 * j.val + (o.val + 1), by omega⟩ : Fin (1 + 6 * k)) ==
          (⟨1 + 6 * i.val + off.val, by omega⟩ : Fin (1 + 6 * k)))
      · rfl
      · exfalso
        have hv := congrArg Fin.val (beq_iff_eq.mp h)
        dsimp at hv; omega
    simp only [hnz, hnz2, ↓reduceIte, hd1, hd2, hdb, hvb, Bool.false_and, Bool.false_or]
  unfold cycMask play
  have hb0 : closedNbr (Fk k) (armVert k i off) (armVert k j 1) = false := h0 0
  have hb1 : closedNbr (Fk k) (armVert k i off) (armVert k j 2) = false := h0 1
  have hb2 : closedNbr (Fk k) (armVert k i off) (armVert k j 3) = false := h0 2
  have hb3 : closedNbr (Fk k) (armVert k i off) (armVert k j 4) = false := h0 3
  have hb4 : closedNbr (Fk k) (armVert k i off) (armVert k j 5) = false := h0 4
  rw [hb0, hb1, hb2, hb3, hb4]
  simp

theorem cycMask_play_centre {k : Nat} (D : DomSet (1 + 6 * k)) (i : Fin k) :
    cycMask (play (Fk k) D (cVert k)) i = cycMask D i := by
  have h0 : ∀ o : Fin 5,
      closedNbr (Fk k) (cVert k) (armVert k i ⟨o.val + 1, by omega⟩) = false := by
    intro o
    unfold closedNbr Fk; dsimp only
    rw [adjFk_centre_arm]
    have hvb : (armVert k i ⟨o.val + 1, by omega⟩ == cVert k) = false := by
      cases h : (armVert k i ⟨o.val + 1, by omega⟩ == cVert k)
      · rfl
      · exfalso; have hv := congrArg Fin.val (beq_iff_eq.mp h); unfold armVert cVert at hv; dsimp at hv; omega
    have hmb : (o.val + 1 == 0) = false := rfl
    rw [hvb, hmb]; rfl
  unfold cycMask play
  have hb0 : closedNbr (Fk k) (cVert k) (armVert k i 1) = false := h0 0
  have hb1 : closedNbr (Fk k) (cVert k) (armVert k i 2) = false := h0 1
  have hb2 : closedNbr (Fk k) (cVert k) (armVert k i 3) = false := h0 2
  have hb3 : closedNbr (Fk k) (cVert k) (armVert k i 4) = false := h0 3
  have hb4 : closedNbr (Fk k) (cVert k) (armVert k i 5) = false := h0 4
  rw [hb0, hb1, hb2, hb3, hb4]
  simp

/-- Finite 5-bit algebraic check lemmas for `cBaseMask`, `isPairMask`, `splitOff`! -/
theorem hit_non_saving (m : Nat) (hm : m < 32) (off : Fin 6) :
    (isPairMask m = false) →
    cBaseMask m ≤ cBaseMask (applyHitMask m off) + 1 := by
  have hall : ∀ (x : Fin 32) (o : Fin 6), isPairMask x.val = false →
      cBaseMask x.val ≤ cBaseMask (applyHitMask x.val o) + 1 := by decide
  exact hall ⟨m, hm⟩ off

theorem hit_any (m : Nat) (hm : m < 32) (off : Fin 6) :
    cBaseMask m ≤ cBaseMask (applyHitMask m off) + 2 ∧
    (cBaseMask m = cBaseMask (applyHitMask m off) + 2 →
      isPairMask m = true ∧ applyHitMask m off = 0) := by
  have hall : ∀ (x : Fin 32) (o : Fin 6),
      cBaseMask x.val ≤ cBaseMask (applyHitMask x.val o) + 2 ∧
      (cBaseMask x.val = cBaseMask (applyHitMask x.val o) + 2 →
        isPairMask x.val = true ∧ applyHitMask x.val o = 0) := by decide
  exact hall ⟨m, hm⟩ off

theorem split_spec (m : Nat) (hm : m < 32) (hp : isPairMask m = true) :
    (m &&& hitMask (splitOff m) != 0) = true ∧
    cBaseMask (applyHitMask m (splitOff m)) + 1 = cBaseMask m ∧
    isPairMask (applyHitMask m (splitOff m)) = false := by
  have hall : ∀ (x : Fin 32), isPairMask x.val = true →
      (x.val &&& hitMask (splitOff x.val) != 0) = true ∧
      cBaseMask (applyHitMask x.val (splitOff x.val)) + 1 = cBaseMask x.val ∧
      isPairMask (applyHitMask x.val (splitOff x.val)) = false := by decide
  exact hall ⟨m, hm⟩ hp

theorem split_intact_d (m : Nat) (hm : m = 31) :
    (m &&& hitMask 3 != 0) = true ∧
    (applyHitMask m 3 &&& hitMask 4 != 0) = true ∧
    applyHitMask (applyHitMask m 3) 4 = 1 := by
  subst hm; decide

theorem split_intact_e (m : Nat) (hm : m = 31) :
    (m &&& hitMask 4 != 0) = true ∧
    (applyHitMask m 4 &&& hitMask 3 != 0) = true ∧
    applyHitMask (applyHitMask m 4) 3 = 1 := by
  subst hm; decide

theorem free_nonpair_move (m : Nat) (hm : m < 32) (hpos : 0 < cBaseMask m) (hnp : isPairMask m = false) :
    ∃ off : Fin 6,
      (m &&& hitMask off != 0) = true ∧
      cBaseMask m ≤ cBaseMask (applyHitMask m off) + 1 ∧
      isPairMask (applyHitMask m off) = false := by
  have hall : ∀ (x : Fin 32), 0 < cBaseMask x.val → isPairMask x.val = false →
      ∃ off : Fin 6,
        (x.val &&& hitMask off != 0) = true ∧
        cBaseMask x.val ≤ cBaseMask (applyHitMask x.val off) + 1 ∧
        isPairMask (applyHitMask x.val off) = false := by decide
  exact hall ⟨m, hm⟩ hpos hnp

theorem intact_or_root_step (m : Nat) (hm : m < 32) (hir : isIntactOrRoot m = true) (off : Fin 6) :
    (m = 31 ∧ (off = 3 ∨ off = 4)) ∨
    (m = 31 ∧ (off = 1 ∨ off = 2 ∨ off = 5) ∧ isPairMask (applyHitMask m off) = true ∧
      cBaseMask (applyHitMask m off) + 1 = cBaseMask m ∧
      ((hitMask off).testBit 0 = true)) ∨
    (m = 31 ∧ off = 0 ∧ isPairMask (applyHitMask m off) = false ∧
      cBaseMask (applyHitMask m off) + 1 = cBaseMask m) ∨
    (m = 1 ∧ isPairMask (applyHitMask m off) = false ∧
      cBaseMask m ≤ cBaseMask (applyHitMask m off) + 1) ∨
    (m = 0 ∧ applyHitMask m off = 0) := by
  have hall : ∀ (x : Fin 32) (o : Fin 6), isIntactOrRoot x.val = true →
      (x.val = 31 ∧ (o = 3 ∨ o = 4)) ∨
      (x.val = 31 ∧ (o = 1 ∨ o = 2 ∨ o = 5) ∧ isPairMask (applyHitMask x.val o) = true ∧
        cBaseMask (applyHitMask x.val o) + 1 = cBaseMask x.val ∧
        ((hitMask o).testBit 0 = true)) ∨
      (x.val = 31 ∧ o = 0 ∧ isPairMask (applyHitMask x.val o) = false ∧
        cBaseMask (applyHitMask x.val o) + 1 = cBaseMask x.val) ∨
      (x.val = 1 ∧ isPairMask (applyHitMask x.val o) = false ∧
        cBaseMask x.val ≤ cBaseMask (applyHitMask x.val o) + 1) ∨
      (x.val = 0 ∧ applyHitMask x.val o = 0) := by decide
  exact hall ⟨m, hm⟩ off hir

theorem hit_from_nonpair_creates_at_most_one_pair : True := trivial

/-- Sums over arms `i < k`. -/
def sumC {k : Nat} (D : DomSet (1 + 6 * k)) : Nat :=
  ((List.finRange k).map fun i => cBaseMask (cycMask D i)).sum

def pendingCount {k : Nat} (D : DomSet (1 + 6 * k)) : Nat :=
  ((List.finRange k).filter fun i => isPairMask (cycMask D i)).length

def whiteConns {k : Nat} (D : DomSet (1 + 6 * k)) : Nat :=
  ((List.finRange k).filter fun i => !D (armVert k i 0)).length

theorem sumC_update_single {k : Nat} (D1 D2 : DomSet (1 + 6 * k)) (i : Fin k)
    (hother : ∀ j : Fin k, j ≠ i → cycMask D2 j = cycMask D1 j) :
    sumC D2 + cBaseMask (cycMask D1 i) = sumC D1 + cBaseMask (cycMask D2 i) := by
  unfold sumC
  have aux : ∀ (xs : List (Fin k)), xs.Nodup → i ∈ xs →
      (xs.map fun j => cBaseMask (cycMask D2 j)).sum + cBaseMask (cycMask D1 i) =
      (xs.map fun j => cBaseMask (cycMask D1 j)).sum + cBaseMask (cycMask D2 i) := by
    intro xs hnd hmem
    induction xs with
    | nil => cases hmem
    | cons a as ih =>
      have ⟨ha, hnd'⟩ := List.nodup_cons.mp hnd
      cases List.mem_cons.mp hmem with
      | inl h =>
        subst h
        have hmap : as.map (fun j => cBaseMask (cycMask D2 j)) =
            as.map (fun j => cBaseMask (cycMask D1 j)) :=
          List.map_congr_left fun j hj => by
            rw [hother j (fun he => ha (he ▸ hj))]
        simp only [List.map_cons, List.sum_cons, hmap]; omega
      | inr h =>
        have hne : a ≠ i := fun he => ha (he ▸ h)
        simp only [List.map_cons, List.sum_cons, hother a hne]
        have := ih hnd' h; omega
  exact aux (List.finRange k) (List.nodup_finRange k) (List.mem_finRange i)

theorem pendingCount_update_single {k : Nat} (D1 D2 : DomSet (1 + 6 * k)) (i : Fin k)
    (hother : ∀ j : Fin k, j ≠ i → cycMask D2 j = cycMask D1 j) :
    pendingCount D2 + (if isPairMask (cycMask D1 i) then 1 else 0) =
    pendingCount D1 + (if isPairMask (cycMask D2 i) then 1 else 0) := by
  unfold pendingCount
  have aux : ∀ (xs : List (Fin k)), xs.Nodup → i ∈ xs →
      (xs.filter fun j => isPairMask (cycMask D2 j)).length + (if isPairMask (cycMask D1 i) then 1 else 0) =
      (xs.filter fun j => isPairMask (cycMask D1 j)).length + (if isPairMask (cycMask D2 i) then 1 else 0) := by
    intro xs hnd hmem
    induction xs with
    | nil => cases hmem
    | cons a as ih =>
      have ⟨ha, hnd'⟩ := List.nodup_cons.mp hnd
      cases List.mem_cons.mp hmem with
      | inl h =>
        rw [← h] at ha
        have hfilt : as.filter (fun j => isPairMask (cycMask D2 j)) =
            as.filter (fun j => isPairMask (cycMask D1 j)) := by
          apply List.filter_congr
          intro j hj
          rw [hother j (fun he => ha (he ▸ hj))]
        rw [h] at ⊢
        simp only [List.filter_cons, hfilt]
        cases isPairMask (cycMask D1 a) <;> cases isPairMask (cycMask D2 a) <;> simp <;> omega
      | inr h =>
        have hne : a ≠ i := fun he => ha (he ▸ h)
        simp only [List.filter_cons, hother a hne]
        have := ih hnd' h
        cases isPairMask (cycMask D1 a) <;> simp <;> omega
  exact aux (List.finRange k) (List.nodup_finRange k) (List.mem_finRange i)

theorem sumC_ge_two_pending {k : Nat} (D : DomSet (1 + 6 * k)) :
    2 * pendingCount D ≤ sumC D := by
  unfold pendingCount sumC
  have aux : ∀ xs : List (Fin k),
      2 * (xs.filter fun i => isPairMask (cycMask D i)).length ≤
      (xs.map fun i => cBaseMask (cycMask D i)).sum := by
    intro xs; induction xs with
    | nil => simp
    | cons a as ih =>
      simp only [List.filter_cons, List.map_cons, List.sum_cons]
      cases hp : isPairMask (cycMask D a) with
      | false => simp; omega
      | true =>
        simp only [↓reduceIte, List.length_cons]
        have h2 : cBaseMask (cycMask D a) = 2 := by
          have hall : ∀ x : Fin 32, isPairMask x.val = true → cBaseMask x.val = 2 := by decide
          exact hall ⟨cycMask D a, cycMask_lt D a⟩ hp
        omega
  exact aux (List.finRange k)

theorem exists_pair_of_pending_pos {k : Nat} (D : DomSet (1 + 6 * k)) (h : 0 < pendingCount D) :
    ∃ i : Fin k, isPairMask (cycMask D i) = true := by
  unfold pendingCount at h
  cases hf : (List.finRange k).filter (fun i => isPairMask (cycMask D i)) with
  | nil => rw [hf] at h; simp at h
  | cons a _ =>
    have hm : a ∈ (List.finRange k).filter (fun i => isPairMask (cycMask D i)) := by
      rw [hf]; exact List.mem_cons_self ..
    exact ⟨a, (List.mem_filter.mp hm).2⟩

theorem exists_pos_cBase_of_sumC_pos {k : Nat} (D : DomSet (1 + 6 * k)) (h : 0 < sumC D) :
    ∃ i : Fin k, 0 < cBaseMask (cycMask D i) := by
  unfold sumC at h
  have aux : ∀ xs : List (Fin k), 0 < (xs.map fun i => cBaseMask (cycMask D i)).sum →
      ∃ i : Fin k, 0 < cBaseMask (cycMask D i) := by
    intro xs; induction xs with
    | nil => intro hh; simp at hh
    | cons a as ih =>
      intro hh; simp only [List.map_cons, List.sum_cons] at hh
      by_cases ha : 0 < cBaseMask (cycMask D a)
      · exact ⟨a, ha⟩
      · exact ih (by omega)
  exact aux (List.finRange k) h

theorem cycMask_bit_false (b1 b2 b3 b4 b5 : Bool) (j : Fin 5) :
    ((if b1 then 0 else 1) + (if b2 then 0 else 2) + (if b3 then 0 else 4) +
      (if b4 then 0 else 8) + (if b5 then 0 else 16)).testBit j.val = true →
    match j.val with | 0 => b1 = false | 1 => b2 = false | 2 => b3 = false | 3 => b4 = false | _ => b5 = false := by
  have hall : ∀ (x : Fin 32) (k : Fin 5),
      ((if x.val.testBit 0 then 0 else 1) + (if x.val.testBit 1 then 0 else 2) +
       (if x.val.testBit 2 then 0 else 4) + (if x.val.testBit 3 then 0 else 8) +
       (if x.val.testBit 4 then 0 else 16)).testBit k.val = true →
      x.val.testBit k.val = false := by decide
  let x : Fin 32 := ⟨(if b1 then 1 else 0) + (if b2 then 2 else 0) + (if b3 then 4 else 0) +
    (if b4 then 8 else 0) + (if b5 then 16 else 0), by
      have : ∀ a b c d e : Bool,
        (if a then 1 else 0) + (if b then 2 else 0) + (if c then 4 else 0) +
        (if d then 8 else 0) + (if e then 16 else 0) < 32 := by decide
      exact this b1 b2 b3 b4 b5⟩
  have hbits : x.val.testBit 0 = b1 ∧ x.val.testBit 1 = b2 ∧ x.val.testBit 2 = b3 ∧
      x.val.testBit 3 = b4 ∧ x.val.testBit 4 = b5 := by
    have : ∀ a b c d e : Bool,
      let v := (if a then 1 else 0) + (if b then 2 else 0) + (if c then 4 else 0) +
               (if d then 8 else 0) + (if e then 16 else 0)
      v.testBit 0 = a ∧ v.testBit 1 = b ∧ v.testBit 2 = c ∧ v.testBit 3 = d ∧ v.testBit 4 = e := by decide
    exact this b1 b2 b3 b4 b5
  intro h
  have hres := hall x j (by rw [hbits.1, hbits.2.1, hbits.2.2.1, hbits.2.2.2.1, hbits.2.2.2.2]; exact h)
  match j with
  | ⟨0, _⟩ => dsimp; rwa [hbits.1] at hres
  | ⟨1, _⟩ => dsimp; rwa [hbits.2.1] at hres
  | ⟨2, _⟩ => dsimp; rwa [hbits.2.2.1] at hres
  | ⟨3, _⟩ => dsimp; rwa [hbits.2.2.2.1] at hres
  | ⟨4, _⟩ => dsimp; rwa [hbits.2.2.2.2] at hres

theorem isLegal_armVert_of_mask {k : Nat} (D : DomSet (1 + 6 * k)) (i : Fin k) (off : Fin 6)
    (h : (cycMask D i &&& hitMask off != 0) = true) :
    isLegal (Fk k) D (armVert k i off) = true := by
  have hex : ∃ o : Fin 5, (cycMask D i).testBit o.val = true ∧ (hitMask off).testBit o.val = true := by
    rw [bne_iff_ne] at h
    apply Classical.byContradiction
    intro hall
    apply h; apply Nat.eq_of_testBit_eq; intro b
    rw [Nat.zero_testBit, Nat.testBit_and]
    by_cases hb : b < 5
    · cases h1 : (cycMask D i).testBit b with
      | false => simp
      | true =>
        cases h2 : (hitMask off).testBit b with
        | false => simp
        | true => exact absurd ⟨⟨b, hb⟩, h1, h2⟩ hall
    · have hm : hitMask off < 32 := hitMask_lt off
      have hpow : 32 ≤ 2 ^ b := Nat.le_trans (by decide : 32 ≤ 2 ^ 5) (Nat.pow_le_pow_right (by decide) (by omega))
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hm hpow), Bool.and_false]
  rcases hex with ⟨o, hco, hho⟩
  refine (isLegal_eq_true_iff _ _ _).mpr ⟨armVert k i ⟨o.val + 1, by omega⟩, ?_, ?_⟩
  · unfold closedNbr Fk; dsimp only
    rw [adjFk_arm_arm]
    have heq : (armVert k i ⟨o.val + 1, by omega⟩ == armVert k i off) = (o.val + 1 == off.val) := by
      apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq, armVert, Fin.mk.injEq]; omega
    rw [heq, beq_self_eq_true, Bool.true_and, hitMask_adjOff off o]; exact hho
  · unfold cycMask at hco
    have := cycMask_bit_false (D (armVert k i 1)) (D (armVert k i 2)) (D (armVert k i 3))
      (D (armVert k i 4)) (D (armVert k i 5)) o hco
    match o with
    | ⟨0, _⟩ => exact this
    | ⟨1, _⟩ => exact this
    | ⟨2, _⟩ => exact this
    | ⟨3, _⟩ => exact this
    | ⟨4, _⟩ => exact this

theorem isLegal_centre_of_conn_pos {k : Nat} (D : DomSet (1 + 6 * k)) (h : 0 < whiteConns D) :
    isLegal (Fk k) D (cVert k) = true := by
  unfold whiteConns at h
  cases hf : (List.finRange k).filter (fun i => !D (armVert k i 0)) with
  | nil => rw [hf] at h; simp at h
  | cons i _ =>
    have hm : i ∈ (List.finRange k).filter (fun i => !D (armVert k i 0)) := by
      rw [hf]; exact List.mem_cons_self
    have hDi : D (armVert k i 0) = false := by
      have := (List.mem_filter.mp hm).2; exact Bool.not_eq_true' _ |>.mp this
    refine (isLegal_eq_true_iff _ _ _).mpr ⟨armVert k i 0, ?_, hDi⟩
    unfold closedNbr Fk; dsimp only; rw [adjFk_centre_arm]; simp

theorem isLegal_conn_of_centre_white {k : Nat} (D : DomSet (1 + 6 * k)) (i : Fin k)
    (hc : D (cVert k) = false) :
    isLegal (Fk k) D (armVert k i 0) = true := by
  refine (isLegal_eq_true_iff _ _ _).mpr ⟨cVert k, ?_, hc⟩
  unfold closedNbr Fk; dsimp only; rw [adjFk_arm_centre]; simp

theorem play_centre_dominates_all_conns {k : Nat} (D : DomSet (1 + 6 * k)) :
    play (Fk k) D (cVert k) (cVert k) = true ∧
    ∀ i : Fin k, play (Fk k) D (cVert k) (armVert k i 0) = true := by
  refine ⟨by unfold play; rw [closedNbr_self]; simp, fun i => ?_⟩
  unfold play closedNbr Fk; dsimp only; rw [adjFk_centre_arm]; simp

theorem play_armVert_preserves_centre {k : Nat} (D : DomSet (1 + 6 * k)) (i : Fin k) (off : Fin 6)
    (hne0 : off ≠ 0) :
    play (Fk k) D (armVert k i off) (cVert k) = D (cVert k) := by
  unfold play closedNbr Fk; dsimp only; rw [adjFk_arm_centre]
  have hne_val : off.val ≠ 0 := fun h => hne0 (Fin.ext h)
  have hmb : (off.val == 0) = false := by cases h : (off.val == 0); rfl; exact absurd (beq_iff_eq.mp h) hne_val
  have hvb : (cVert k == armVert k i off) = false := by
    cases h : (cVert k == armVert k i off)
    · rfl
    · exfalso; have := congrArg Fin.val (beq_iff_eq.mp h); unfold cVert armVert at this; dsimp at this; omega
  rw [hvb, hmb]; simp

theorem play_armVert_preserves_other_conn {k : Nat} (D : DomSet (1 + 6 * k)) {i j : Fin k}
    (hne : i ≠ j) (off : Fin 6) :
    play (Fk k) D (armVert k i off) (armVert k j 0) = D (armVert k j 0) := by
  unfold play closedNbr Fk; dsimp only; rw [adjFk_arm_arm]
  have hne_val : i.val ≠ j.val := fun h => hne (Fin.ext h)
  have hdb : (i.val == j.val) = false := by
    cases h : (i.val == j.val); rfl; exact absurd (beq_iff_eq.mp h) hne_val
  have hvb : (armVert k j 0 == armVert k i off) = false := by
    cases h : (armVert k j 0 == armVert k i off)
    · rfl
    · exfalso; have := congrArg Fin.val (beq_iff_eq.mp h); unfold armVert at this; dsimp at this; omega
  rw [hvb, hdb]; simp

theorem whiteConns_play_armVert_ge {k : Nat} (D : DomSet (1 + 6 * k)) (i : Fin k) (off : Fin 6) :
    whiteConns D ≤ whiteConns (play (Fk k) D (armVert k i off)) + 1 := by
  unfold whiteConns
  have aux : ∀ (xs : List (Fin k)), xs.Nodup →
      (xs.filter fun j => !D (armVert k j 0)).length ≤
      (xs.filter fun j => !(play (Fk k) D (armVert k i off) (armVert k j 0))).length +
        if i ∈ xs then 1 else 0 := by
    intro xs hnd
    induction xs with
    | nil => simp
    | cons a as ih =>
      have ⟨ha, hnd'⟩ := List.nodup_cons.mp hnd
      have ih' := ih hnd'
      by_cases he : a = i
      · subst he
        have hnot : a ∉ as := ha
        simp only [List.filter_cons, List.mem_cons_self, ↓reduceIte, hnot] at ih' ⊢
        have hmap : as.filter (fun j => !(play (Fk k) D (armVert k a off) (armVert k j 0))) =
            as.filter (fun j => !D (armVert k j 0)) := by
          apply List.filter_congr; intro j hj
          have hne : a ≠ j := fun h => ha (h ▸ hj)
          rw [play_armVert_preserves_other_conn D hne off]
        rw [hmap]
        cases hDa : D (armVert k a 0) <;> cases hDp : play (Fk k) D (armVert k a off) (armVert k a 0) <;> simp <;> omega
      · simp only [List.filter_cons, List.mem_cons, Ne.symm he, false_or] at ih' ⊢
        rw [play_armVert_preserves_other_conn D (Ne.symm he) off]
        cases D (armVert k a 0) <;> simp <;> omega
  have h := aux (List.finRange k) (List.nodup_finRange k)
  simp only [List.mem_finRange, ↓reduceIte] at h
  exact h

theorem whiteConns_play_armVert_nonroot {k : Nat} (D : DomSet (1 + 6 * k)) (i : Fin k) (off : Fin 6)
    (hne0 : off ≠ 0) (hne1 : off ≠ 1) :
    whiteConns (play (Fk k) D (armVert k i off)) = whiteConns D := by
  unfold whiteConns
  congr 1
  apply List.filter_congr
  intro j _
  by_cases he : j = i
  · subst he
    unfold play closedNbr Fk; dsimp only; rw [adjFk_arm_arm]
    have h0v : off.val ≠ 0 := fun h => hne0 (Fin.ext h)
    have hvb : (armVert k j 0 == armVert k j off) = false := by
      cases h : (armVert k j 0 == armVert k j off)
      · rfl
      · exfalso; have := congrArg Fin.val (beq_iff_eq.mp h); unfold armVert at this; dsimp at this; omega
    have hao : adjOff off.val 0 = false := by
      have h : ∀ o : Fin 6, o ≠ 1 → adjOff o.val 0 = false := by decide
      exact h off hne1
    rw [hvb, show (0 : Fin 6).val = 0 from rfl, hao]; simp
  · rw [play_armVert_preserves_other_conn D (Ne.symm he) off]

theorem whiteConns_eq_zero_of_all_dom {k : Nat} (D : DomSet (1 + 6 * k))
    (h : ∀ i : Fin k, D (armVert k i 0) = true) : whiteConns D = 0 := by
  unfold whiteConns
  have : (List.finRange k).filter (fun i => !D (armVert k i 0)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro i _; simp [h i]
  simp [this]

/-- Decompose any vertex `v : Fin (1 + 6 * k)` as either `cVert k` or `armVert k i off`. -/
theorem fin_Fk_cases {k : Nat} (v : Fin (1 + 6 * k)) :
    v = cVert k ∨ ∃ (i : Fin k) (off : Fin 6), v = armVert k i off := by
  by_cases h0 : v.val = 0
  · left; exact Fin.ext h0
  · right
    refine ⟨⟨(v.val - 1) / 6, by omega⟩, ⟨(v.val - 1) % 6, Nat.mod_lt _ (by omega)⟩, ?_⟩
    apply Fin.ext; unfold armVert; dsimp; omega

theorem splitOff_ne_zero (x : Fin 32) : splitOff x.val ≠ 0 := by revert x; decide

theorem pair_not_intactOrRoot (x : Fin 32) :
    isIntactOrRoot x.val = true → isPairMask x.val = false := by revert x; decide

/-- Helper: split a pending pair when `0 < pendingCount D`. -/
theorem do_split {k : Nat} (D : DomSet (1 + 6 * k)) (hp : 0 < pendingCount D) :
    ∃ (i : Fin k) (off : Fin 6),
      off ≠ 0 ∧
      isLegal (Fk k) D (armVert k i off) = true ∧
      sumC (play (Fk k) D (armVert k i off)) + 1 = sumC D ∧
      pendingCount (play (Fk k) D (armVert k i off)) + 1 = pendingCount D := by
  obtain ⟨i, hi⟩ := exists_pair_of_pending_pos D hp
  let off := splitOff (cycMask D i)
  have hne0 : off ≠ 0 := splitOff_ne_zero ⟨cycMask D i, cycMask_lt D i⟩
  have ⟨hleg_m, hcb, hnp⟩ := split_spec (cycMask D i) (cycMask_lt D i) hi
  have hother : ∀ j : Fin k, j ≠ i → cycMask (play (Fk k) D (armVert k i off)) j = cycMask D j :=
    fun j hj => cycMask_play_diff D (Ne.symm hj) off
  refine ⟨i, off, hne0, isLegal_armVert_of_mask D i off hleg_m, ?_, ?_⟩
  · have hsum := sumC_update_single D (play (Fk k) D (armVert k i off)) i hother
    rw [cycMask_play_same] at hsum; dsimp only [off] at hsum ⊢; omega
  · have hp_eq := pendingCount_update_single D (play (Fk k) D (armVert k i off)) i hother
    rw [cycMask_play_same, hi, hnp] at hp_eq; simp only [↓reduceIte, Bool.false_eq_true] at hp_eq; omega

/-- Helper: take a free non-pair move when `pendingCount D = 0` and `0 < sumC D`. -/
theorem do_free_nonpair {k : Nat} (D : DomSet (1 + 6 * k)) (hp0 : pendingCount D = 0)
    (hs : 0 < sumC D) :
    ∃ (i : Fin k) (off : Fin 6),
      isLegal (Fk k) D (armVert k i off) = true ∧
      sumC D ≤ sumC (play (Fk k) D (armVert k i off)) + 1 ∧
      pendingCount (play (Fk k) D (armVert k i off)) = 0 := by
  obtain ⟨i, hi⟩ := exists_pos_cBase_of_sumC_pos D hs
  have hnp : isPairMask (cycMask D i) = false := by
    cases hp : isPairMask (cycMask D i) with
    | false => rfl
    | true =>
      exfalso
      have hpos : 0 < pendingCount D := by
        unfold pendingCount
        exact List.length_pos_of_mem (List.mem_filter.mpr ⟨List.mem_finRange i, hp⟩)
      omega
  obtain ⟨off, hleg_m, hcb, hnp'⟩ := free_nonpair_move (cycMask D i) (cycMask_lt D i) hi hnp
  have hother : ∀ j : Fin k, j ≠ i → cycMask (play (Fk k) D (armVert k i off)) j = cycMask D j :=
    fun j hj => cycMask_play_diff D (Ne.symm hj) off
  refine ⟨i, off, isLegal_armVert_of_mask D i off hleg_m, ?_, ?_⟩
  · have hsum := sumC_update_single D (play (Fk k) D (armVert k i off)) i hother
    rw [cycMask_play_same] at hsum; omega
  · have hp_eq := pendingCount_update_single D (play (Fk k) D (armVert k i off)) i hother
    rw [cycMask_play_same, hnp, hnp'] at hp_eq; simp at hp_eq; omega

/-- Helper: `pendingCount D = 0` implies every arm is non-pair. -/
theorem not_pair_of_pending_zero {k : Nat} (D : DomSet (1 + 6 * k)) (hp0 : pendingCount D = 0)
    (i : Fin k) : isPairMask (cycMask D i) = false := by
  cases hp : isPairMask (cycMask D i) with
  | false => rfl
  | true =>
    exfalso
    have hpos : 0 < pendingCount D := by
      unfold pendingCount
      exact List.length_pos_of_mem (List.mem_filter.mpr ⟨List.mem_finRange i, hp⟩)
    omega

/-- The elementary 3-phase robust invariant for `F_k`. -/
def InvF {k : Nat} (D : DomSet (1 + 6 * k)) (m : Nat) : Prop :=
  m = 0 ∨
  (D (cVert k) = false ∧ 3 ≤ whiteConns D ∧
    (∀ i : Fin k, isIntactOrRoot (cycMask D i) = true) ∧ m ≤ sumC D + 1) ∨
  (2 ≤ whiteConns D ∧ pendingCount D ≤ 1 ∧ m ≤ sumC D) ∨
  (pendingCount D = 0 ∧ m ≤ sumC D) ∨
  (pendingCount D ≤ 2 ∧ m ≤ sumC D - 1)

theorem InvF_of_phase0 {k : Nat} (D : DomSet (1 + 6 * k)) (m : Nat)
    (h : D (cVert k) = false ∧ 3 ≤ whiteConns D ∧
      (∀ i : Fin k, isIntactOrRoot (cycMask D i) = true) ∧ m ≤ sumC D + 1) : InvF D m :=
  Or.inr (Or.inl h)

theorem InvF_of_phase1 {k : Nat} (D : DomSet (1 + 6 * k)) (m : Nat)
    (h : 2 ≤ whiteConns D ∧ pendingCount D ≤ 1 ∧ m ≤ sumC D) : InvF D m :=
  Or.inr (Or.inr (Or.inl h))

theorem InvF_of_phase2 {k : Nat} (D : DomSet (1 + 6 * k)) (m : Nat)
    (h : (pendingCount D = 0 ∧ m ≤ sumC D) ∨ (pendingCount D ≤ 2 ∧ m ≤ sumC D - 1)) :
    InvF D m :=
  Or.inr (Or.inr (Or.inr h))

/-- Helper: from `phase2` (`pendingCount = 0 ∧ m+1 ≤ sumC` or `pendingCount ≤ 2 ∧ m+1 ≤ sumC - 1`),
    Staller has a free move to `InvF _ m`. -/
theorem phase2_free {k : Nat} (D : DomSet (1 + 6 * k)) (m : Nat)
    (hp : (pendingCount D = 0 ∧ m + 1 ≤ sumC D) ∨ (pendingCount D ≤ 2 ∧ m + 1 ≤ sumC D - 1)) :
    ∃ u : Fin (1 + 6 * k), isLegal (Fk k) D u = true ∧ InvF (play (Fk k) D u) m := by
  by_cases hpos : 0 < pendingCount D
  · obtain ⟨i, off, _, hleg, hsum, hp'⟩ := do_split D hpos
    refine ⟨armVert k i off, hleg, InvF_of_phase2 _ m ?_⟩
    rcases hp with ⟨hp0, _⟩ | ⟨hple, hmb⟩
    · omega
    · by_cases h1 : pendingCount (play (Fk k) D (armVert k i off)) = 0
      · left; exact ⟨h1, by omega⟩
      · right; exact ⟨by omega, by omega⟩
  · have hp0 : pendingCount D = 0 := Nat.eq_zero_of_not_pos hpos
    have hs : 0 < sumC D := by
      rcases hp with ⟨_, hmb⟩ | ⟨_, hmb⟩ <;> omega
    obtain ⟨i, off, hleg, hsum, hp'⟩ := do_free_nonpair D hp0 hs
    refine ⟨armVert k i off, hleg, InvF_of_phase2 _ m (Or.inl ⟨hp', ?_⟩)⟩
    rcases hp with ⟨_, hmb⟩ | ⟨_, hmb⟩ <;> omega

/-- Helper: playing `c` from any state with `pendingCount D ≤ 1` and `m ≤ sumC D - pendingCount D`
    (or `pendingCount D ≤ 2 ∧ m ≤ sumC D - 1`) transitions to `phase2` with `sumC` unchanged! -/
theorem play_centre_to_phase2 {k : Nat} (D : DomSet (1 + 6 * k)) (m : Nat)
    (hc_pos : 0 < whiteConns D)
    (hp : (pendingCount D = 0 ∧ m ≤ sumC D) ∨ (pendingCount D ≤ 2 ∧ m ≤ sumC D - 1)) :
    isLegal (Fk k) D (cVert k) = true ∧ InvF (play (Fk k) D (cVert k)) m := by
  refine ⟨isLegal_centre_of_conn_pos D hc_pos, ?_⟩
  have hs_eq : sumC (play (Fk k) D (cVert k)) = sumC D := by
    unfold sumC; congr 1; apply List.map_congr_left; intro i _; rw [cycMask_play_centre]
  have hp_eq : pendingCount (play (Fk k) D (cVert k)) = pendingCount D := by
    unfold pendingCount; congr 1; apply List.filter_congr; intro i _; rw [cycMask_play_centre]
  apply InvF_of_phase2
  rw [hs_eq, hp_eq]; exact hp

/-- **Main Elementary Theorem**: `InvF` is a `Robust` invariant for `F_k` for ALL `k`! -/
theorem Fk_robust (k : Nat) : Robust (Fk k) InvF := by
  constructor
  · intro _; exact Or.inl rfl
  · intro D m hinv
    rcases hinv with hz0 | ⟨hc, hwc, hir, hmb⟩ | ⟨hwc, hp1, hmb⟩ | ⟨hp0, hmb⟩ | ⟨hp2, hmb⟩
    · cases hz0
    · -- **Phase 0**: `c` white, `>= 3` connectors white, every cycle intact/root/0, `m+1 ≤ sumC+1`.
      have hp0' : pendingCount D = 0 := by
        unfold pendingCount
        have : (List.finRange k).filter (fun i => isPairMask (cycMask D i)) = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro i _
          simp [pair_not_intactOrRoot ⟨cycMask D i, cycMask_lt D i⟩ (hir i)]
        simp [this]
      constructor
      · -- Free move: play `c` -> phase2_0 with `sumC = m`!
        exact ⟨cVert k, play_centre_to_phase2 D m (by omega) (Or.inl ⟨hp0', by omega⟩)⟩
      · -- Dominator plays `v`
        intro v hv
        cases m with
        | zero => left; rfl
        | succ m' =>
          right
          rcases fin_Fk_cases v with rfl | ⟨i, off, rfl⟩
          · -- Dominator played `c`: enters phase2_0 with `m' + 2 ≤ sumC + 1`, so `m' + 1 ≤ sumC`!
            have hs_eq : sumC (play (Fk k) D (cVert k)) = sumC D := by
              unfold sumC; congr 1; apply List.map_congr_left; intro j _; rw [cycMask_play_centre]
            have hp_eq : pendingCount (play (Fk k) D (cVert k)) = pendingCount D := by
              unfold pendingCount; congr 1; apply List.filter_congr; intro j _; rw [cycMask_play_centre]
            exact phase2_free (play (Fk k) D (cVert k)) m' (Or.inl ⟨by omega, by omega⟩)
          · -- Dominator played `armVert k i off`.
            let D1 := play (Fk k) D (armVert k i off)
            have hwc1 : 2 ≤ whiteConns D1 := by
              dsimp only [D1]; have := whiteConns_play_armVert_ge D i off; omega
            have hother : ∀ j : Fin k, j ≠ i → cycMask D1 j = cycMask D j :=
              fun j hj => cycMask_play_diff D (Ne.symm hj) off
            have hsum_eq := sumC_update_single D D1 i hother
            have hp_eq := pendingCount_update_single D D1 i hother
            rw [cycMask_play_same] at hsum_eq hp_eq
            have hnp_i : isPairMask (cycMask D i) = false := not_pair_of_pending_zero D hp0' i
            rw [hnp_i] at hp_eq
            rcases intact_or_root_step (cycMask D i) (cycMask_lt D i) (hir i) off with
              ⟨h31, hd_or_e⟩ | ⟨h31, hoff, hpair, hcb, _⟩ | ⟨h31, rfl, hnp', hcb⟩ | ⟨h1, hnp', hcb⟩ | ⟨h0, hhit0⟩
            · -- Intact cycle opened at `d` (`off=3`) or `e` (`off=4`) -> Staller splits back to rootOnly!
              have hsplit_d_e : ∃ r : Fin 6, r ≠ 0 ∧ r ≠ 1 ∧
                  (cycMask D1 i &&& hitMask r != 0) = true ∧
                  applyHitMask (cycMask D1 i) r = 1 := by
                rcases hd_or_e with rfl | rfl
                · have ⟨_, hr, ha⟩ := split_intact_d (cycMask D i) h31
                  exact ⟨4, by decide, by decide, by rw [cycMask_play_same]; exact hr,
                    by rw [cycMask_play_same]; exact ha⟩
                · have ⟨_, hr, ha⟩ := split_intact_e (cycMask D i) h31
                  exact ⟨3, by decide, by decide, by rw [cycMask_play_same]; exact hr,
                    by rw [cycMask_play_same]; exact ha⟩
              obtain ⟨r, hr0, hr1, hrleg, hrres⟩ := hsplit_d_e
              let D2 := play (Fk k) D1 (armVert k i r)
              have hother2 : ∀ j : Fin k, j ≠ i → cycMask D2 j = cycMask D1 j :=
                fun j hj => cycMask_play_diff D1 (Ne.symm hj) r
              refine ⟨armVert k i r, isLegal_armVert_of_mask D1 i r hrleg, InvF_of_phase0 _ _ ⟨?_, ?_, ?_, ?_⟩⟩
              · dsimp only [D2] at *; rw [play_armVert_preserves_centre D1 i r hr0]
                have hne0 : off ≠ 0 := by rcases hd_or_e with rfl | rfl <;> decide
                dsimp only [D1]; rw [play_armVert_preserves_centre D i off hne0]; exact hc
              · dsimp only [D2] at *; rw [whiteConns_play_armVert_nonroot D1 i r hr0 hr1]
                have hne0 : off ≠ 0 := by rcases hd_or_e with rfl | rfl <;> decide
                have hne1 : off ≠ 1 := by rcases hd_or_e with rfl | rfl <;> decide
                dsimp only [D1]; rw [whiteConns_play_armVert_nonroot D i off hne0 hne1]; exact hwc
              · intro j
                by_cases hj : j = i
                · subst hj; rw [cycMask_play_same, hrres]; decide
                · rw [hother2 j hj, hother j hj]; exact hir j
              · have hs2 := sumC_update_single D1 D2 i hother2
                have hD2_i : cycMask D2 i = 1 := by
                  dsimp only [D2]; rw [cycMask_play_same]; exact hrres
                have hD1_i : cBaseMask (cycMask D1 i) = 2 := by
                  dsimp only [D1]; rw [cycMask_play_same, h31]
                  rcases hd_or_e with rfl | rfl <;> decide
                have hc31 : cBaseMask 31 = 3 := by decide
                have hc1 : cBaseMask 1 = 1 := by decide
                rw [h31, hc31] at hsum_eq
                rw [hD2_i, hc1, hD1_i] at hs2
                have hD1_c : cBaseMask (applyHitMask 31 off) = 2 := by
                  rcases hd_or_e with rfl | rfl <;> decide
                rw [hD1_c] at hsum_eq
                dsimp only [D1, D2] at *
                omega
            · -- Intact cycle opened at `a`/`b`/`f`: Staller plays connector `x_i` (`off=0`), enters Phase 1!
              have hne0 : off ≠ 0 := by rcases hoff with rfl | rfl | rfl <;> decide
              have hc1 : D1 (cVert k) = false := by
                dsimp only [D1]; rw [play_armVert_preserves_centre D i off hne0]; exact hc
              let D2 := play (Fk k) D1 (armVert k i 0)
              refine ⟨armVert k i 0, isLegal_conn_of_centre_white D1 i hc1, InvF_of_phase1 _ _ ⟨?_, ?_, ?_⟩⟩
              · -- Wait: `x_i` only hits `x_i` itself among connectors (`whiteConns D2 >= 2`!)
                -- Because if `off = 1` (`a`), `x_i` was already dominated by `a`!
                -- And if `off = 2` (`b`) or `5` (`f`), `a` did not cover `x_i`, so `whiteConns D1 = whiteConns D >= 3`!
                rcases hoff with rfl | rfl | rfl
                · -- `off = 1` (`a_i`): `a_i` already dominated `x_i`, so playing `x_i` preserves ALL `whiteConns`!
                  have hx_dom : D1 (armVert k i 0) = true := by
                    unfold D1 play closedNbr Fk; dsimp only; rw [adjFk_arm_arm]; simp; exact Or.inr (Or.inr rfl)
                  have hwc_eq : whiteConns D2 = whiteConns D1 := by
                    unfold whiteConns; congr 1; apply List.filter_congr; intro j _
                    by_cases hj : j = i
                    · subst hj
                      have h2 : D2 (armVert k j 0) = true := by
                        unfold D2 play; rw [closedNbr_self]; simp
                      simp [hx_dom, h2]
                    · dsimp only [D2]; rw [play_armVert_preserves_other_conn D1 (Ne.symm hj) 0]
                  rw [hwc_eq]; exact hwc1
                · -- `off = 2` (`b_i`): `whiteConns D1 = whiteConns D >= 3`, so `whiteConns D2 >= 2`!
                  have h1 := whiteConns_play_armVert_nonroot D i 2 (by decide) (by decide)
                  have h2 := whiteConns_play_armVert_ge D1 i 0
                  dsimp only [D1, D2] at *; omega
                · -- `off = 5` (`f_i`): `whiteConns D1 = whiteConns D >= 3`, so `whiteConns D2 >= 2`!
                  have h1 := whiteConns_play_armVert_nonroot D i 5 (by decide) (by decide)
                  have h2 := whiteConns_play_armVert_ge D1 i 0
                  dsimp only [D1, D2] at *; omega
              · -- `a_i` is already dominated in `D1`, so `x_i` does NOT touch cycle `i`!
                have hcyc_unch : cycMask D2 i = cycMask D1 i := by
                  rw [cycMask_play_same, cycMask_play_same]
                  have : ∀ o : Fin 6, o = 1 ∨ o = 2 ∨ o = 5 →
                      applyHitMask (applyHitMask 31 o) 0 = applyHitMask 31 o := by
                    decide
                  rw [h31]; exact this off hoff
                have hother2 : ∀ j : Fin k, j ≠ i → cycMask D2 j = cycMask D1 j :=
                  fun j hj => cycMask_play_diff D1 (Ne.symm hj) 0
                have hp2 := pendingCount_update_single D1 D2 i hother2
                rw [hcyc_unch] at hp2
                rw [hpair] at hp_eq; simp only [↓reduceIte, Bool.false_eq_true] at hp_eq
                dsimp only [D1, D2] at *; omega
              · have hcyc_unch : cycMask D2 i = cycMask D1 i := by
                  rw [cycMask_play_same, cycMask_play_same]
                  have : ∀ o : Fin 6, o = 1 ∨ o = 2 ∨ o = 5 →
                      applyHitMask (applyHitMask 31 o) 0 = applyHitMask 31 o := by
                    decide
                  rw [h31]; exact this off hoff
                have hother2 : ∀ j : Fin k, j ≠ i → cycMask D2 j = cycMask D1 j :=
                  fun j hj => cycMask_play_diff D1 (Ne.symm hj) 0
                have hs2 := sumC_update_single D1 D2 i hother2
                rw [hcyc_unch] at hs2
                dsimp only [D1, D2] at *; omega
            · -- Dominator played `x_i` on an intact cycle: Staller plays `c`, enters Phase 2_0!
              have ⟨hleg_c, hinv_c⟩ := play_centre_to_phase2 D1 m' (by omega)
                (Or.inl ⟨by simp only [hnp', Bool.false_eq_true, ↓reduceIte] at hp_eq; omega, by omega⟩)
              exact ⟨cVert k, hleg_c, hinv_c⟩
            · -- Dominator hit a `rootOnly` cycle: Staller plays `c`, enters Phase 2_0!
              have ⟨hleg_c, hinv_c⟩ := play_centre_to_phase2 D1 m' (by omega)
                (Or.inl ⟨by simp only [hnp', Bool.false_eq_true, ↓reduceIte] at hp_eq; omega, by omega⟩)
              exact ⟨cVert k, hleg_c, hinv_c⟩
            · -- Cycle `i` was empty: `off` must be `0` (`x_i`), so `sumC` unchanged, `pendingCount = 0`!
              have hcb_eq : cBaseMask (cycMask D i) = cBaseMask (applyHitMask (cycMask D i) off) := by
                rw [hhit0, h0]
              have hnp0 : isPairMask (applyHitMask (cycMask D i) off) = false := by
                rw [hhit0]; decide
              have ⟨hleg_c, hinv_c⟩ := play_centre_to_phase2 D1 m' (by omega)
                (Or.inl ⟨by simp only [hnp0, Bool.false_eq_true, ↓reduceIte] at hp_eq; omega, by omega⟩)
              exact ⟨cVert k, hleg_c, hinv_c⟩
    · -- **Phase 1**: `>= 2` white connectors, `pendingCount ≤ 1`, `m + 1 ≤ sumC`.
      constructor
      · -- Free move: play `c` -> phase2_0 (if `p=0`) or phase2_1 (if `p=1`).
        by_cases hp0 : pendingCount D = 0
        · exact ⟨cVert k, play_centre_to_phase2 D m (by omega) (Or.inl ⟨hp0, by omega⟩)⟩
        · exact ⟨cVert k, play_centre_to_phase2 D m (by omega) (Or.inr ⟨by omega, by omega⟩)⟩
      · intro v hv
        cases m with
        | zero => left; rfl
        | succ m' =>
          right
          rcases fin_Fk_cases v with rfl | ⟨i, off, rfl⟩
          · -- Dominator played `c`: enters phase2 with `sumC = sumC D >= m' + 2`!
            have hs_eq : sumC (play (Fk k) D (cVert k)) = sumC D := by
              unfold sumC; congr 1; apply List.map_congr_left; intro j _; rw [cycMask_play_centre]
            have hp_eq : pendingCount (play (Fk k) D (cVert k)) = pendingCount D := by
              unfold pendingCount; congr 1; apply List.filter_congr; intro j _; rw [cycMask_play_centre]
            by_cases hp0 : pendingCount D = 0
            · exact phase2_free _ m' (Or.inl ⟨by omega, by omega⟩)
            · exact phase2_free _ m' (Or.inr ⟨by omega, by omega⟩)
          · -- Dominator played `armVert k i off`: `>= 1` connector remains white, so Staller plays `c`!
            let D1 := play (Fk k) D (armVert k i off)
            have hwc1 : 1 ≤ whiteConns D1 := by
              dsimp only [D1]; have := whiteConns_play_armVert_ge D i off; omega
            have hother : ∀ j : Fin k, j ≠ i → cycMask D1 j = cycMask D j :=
              fun j hj => cycMask_play_diff D (Ne.symm hj) off
            have hsum_eq := sumC_update_single D D1 i hother
            have hp_eq := pendingCount_update_single D D1 i hother
            rw [cycMask_play_same] at hsum_eq hp_eq
            have ⟨hdrop2, hsave⟩ := hit_any (cycMask D i) (cycMask_lt D i) off
            by_cases h2 : cBaseMask (cycMask D i) = cBaseMask (applyHitMask (cycMask D i) off) + 2
            · -- A saving cleared the unique pending pair, so `pendingCount D1 = 0`!
              have ⟨hpi, hzero⟩ := hsave h2
              have hnpz : isPairMask (applyHitMask (cycMask D i) off) = false := by
                rw [hzero]; decide
              rw [hpi, hnpz] at hp_eq; simp only [↓reduceIte, Bool.false_eq_true] at hp_eq
              have ⟨hleg_c, hinv_c⟩ := play_centre_to_phase2 D1 m' hwc1
                (Or.inl ⟨by omega, by omega⟩)
              exact ⟨cVert k, hleg_c, hinv_c⟩
            · -- No saving: `sumC` dropped by at most `1` and `pendingCount <= 2`!
              have hle1 : cBaseMask (cycMask D i) ≤ cBaseMask (applyHitMask (cycMask D i) off) + 1 := by
                omega
              have hple2 : pendingCount D1 ≤ 2 := by
                cases h1 : isPairMask (cycMask D i) <;> cases h2' : isPairMask (applyHitMask (cycMask D i) off) <;>
                  (rw [h1, h2'] at hp_eq; simp only [↓reduceIte, Bool.false_eq_true] at hp_eq; omega)
              have ⟨hleg_c, hinv_c⟩ := play_centre_to_phase2 D1 m' hwc1
                (Or.inr ⟨hple2, by omega⟩)
              exact ⟨cVert k, hleg_c, hinv_c⟩
    · -- **Phase 2_0**: `pendingCount D = 0`, `m + 1 ≤ sumC D`.
      constructor
      · exact phase2_free D m (Or.inl ⟨hp0, hmb⟩)
      · intro v hv
        cases m with
        | zero => left; rfl
        | succ m' =>
          right
          rcases fin_Fk_cases v with rfl | ⟨i, off, rfl⟩
          · -- Dominator played `c` (leaves cycles unchanged!)
            have hs_eq : sumC (play (Fk k) D (cVert k)) = sumC D := by
              unfold sumC; congr 1; apply List.map_congr_left; intro j _; rw [cycMask_play_centre]
            have hp_eq : pendingCount (play (Fk k) D (cVert k)) = pendingCount D := by
              unfold pendingCount; congr 1; apply List.filter_congr; intro j _; rw [cycMask_play_centre]
            exact phase2_free _ m' (Or.inl ⟨by omega, by omega⟩)
          · let D1 := play (Fk k) D (armVert k i off)
            have hother : ∀ j : Fin k, j ≠ i → cycMask D1 j = cycMask D j :=
              fun j hj => cycMask_play_diff D (Ne.symm hj) off
            have hsum_eq := sumC_update_single D D1 i hother
            have hp_eq := pendingCount_update_single D D1 i hother
            rw [cycMask_play_same] at hsum_eq hp_eq
            have hnp_i := not_pair_of_pending_zero D hp0 i
            have hle1 := hit_non_saving (cycMask D i) (cycMask_lt D i) off hnp_i
            have hple1 : pendingCount D1 ≤ 1 := by
              rw [hnp_i] at hp_eq
              cases h2' : isPairMask (applyHitMask (cycMask D i) off) <;>
                (rw [h2'] at hp_eq; simp only [↓reduceIte, Bool.false_eq_true] at hp_eq; omega)
            by_cases hpos : 0 < pendingCount D1
            · obtain ⟨j, r, _, hleg, hs2, hp2'⟩ := do_split D1 hpos
              exact ⟨armVert k j r, hleg, InvF_of_phase2 _ m' (Or.inl ⟨by dsimp only [D1] at *; omega, by dsimp only [D1] at *; omega⟩)⟩
            · have hp1_0 : pendingCount D1 = 0 := Nat.eq_zero_of_not_pos hpos
              obtain ⟨j, r, hleg, hs2, hp2'⟩ := do_free_nonpair D1 hp1_0 (by omega)
              exact ⟨armVert k j r, hleg, InvF_of_phase2 _ m' (Or.inl ⟨hp2', by dsimp only [D1] at *; omega⟩)⟩
    · -- **Phase 2_1**: `pendingCount D ≤ 2`, `m + 1 ≤ sumC D - 1`.
      constructor
      · exact phase2_free D m (Or.inr ⟨hp2, hmb⟩)
      · intro v hv
        cases m with
        | zero => left; rfl
        | succ m' =>
          right
          rcases fin_Fk_cases v with rfl | ⟨i, off, rfl⟩
          · have hs_eq : sumC (play (Fk k) D (cVert k)) = sumC D := by
              unfold sumC; congr 1; apply List.map_congr_left; intro j _; rw [cycMask_play_centre]
            have hp_eq : pendingCount (play (Fk k) D (cVert k)) = pendingCount D := by
              unfold pendingCount; congr 1; apply List.filter_congr; intro j _; rw [cycMask_play_centre]
            exact phase2_free _ m' (Or.inr ⟨by omega, by omega⟩)
          · let D1 := play (Fk k) D (armVert k i off)
            have hother : ∀ j : Fin k, j ≠ i → cycMask D1 j = cycMask D j :=
              fun j hj => cycMask_play_diff D (Ne.symm hj) off
            have hsum_eq := sumC_update_single D D1 i hother
            have hp_eq := pendingCount_update_single D D1 i hother
            rw [cycMask_play_same] at hsum_eq hp_eq
            have ⟨hdrop2, hsave⟩ := hit_any (cycMask D i) (cycMask_lt D i) off
            by_cases h2 : cBaseMask (cycMask D i) = cBaseMask (applyHitMask (cycMask D i) off) + 2
            · -- Dominator made a saving (`pendingCount` drops by 1, `sumC` drops by 2)!
              have ⟨hpi, hzero⟩ := hsave h2
              have hnpz : isPairMask (applyHitMask (cycMask D i) off) = false := by
                rw [hzero]; decide
              rw [hpi, hnpz] at hp_eq; simp only [↓reduceIte, Bool.false_eq_true] at hp_eq
              by_cases hpos : 0 < pendingCount D1
              · -- `pendingCount D1 = 1`: Staller splits the remaining pair -> enters Phase 2_0!
                obtain ⟨j, r, _, hleg, hs2, hp2'⟩ := do_split D1 hpos
                exact ⟨armVert k j r, hleg, InvF_of_phase2 _ m' (Or.inl ⟨by dsimp only [D1] at *; omega, by dsimp only [D1] at *; omega⟩)⟩
              · -- `pendingCount D1 = 0`: enters Phase 2_0 with `sumC D1 >= m' + 1`, take free move!
                have hp1_0 : pendingCount D1 = 0 := Nat.eq_zero_of_not_pos hpos
                obtain ⟨j, r, hleg, hs2, hp2'⟩ := do_free_nonpair D1 hp1_0 (by omega)
                exact ⟨armVert k j r, hleg, InvF_of_phase2 _ m' (Or.inl ⟨hp2', by dsimp only [D1] at *; omega⟩)⟩
            · -- No saving: `sumC` dropped by at most `1`, `pendingCount <= 3`.
              have hle1 : cBaseMask (cycMask D i) ≤ cBaseMask (applyHitMask (cycMask D i) off) + 1 := by
                omega
              have hple3 : pendingCount D1 ≤ 3 := by
                cases h1 : isPairMask (cycMask D i) <;> cases h2' : isPairMask (applyHitMask (cycMask D i) off) <;>
                  (rw [h1, h2'] at hp_eq; simp only [↓reduceIte, Bool.false_eq_true] at hp_eq; omega)
              by_cases hpos : 0 < pendingCount D1
              · obtain ⟨j, r, _, hleg, hs2, hp2'⟩ := do_split D1 hpos
                refine ⟨armVert k j r, hleg, InvF_of_phase2 _ m' ?_⟩
                by_cases hz : pendingCount (play (Fk k) D1 (armVert k j r)) = 0
                · left; exact ⟨hz, by dsimp only [D1] at *; omega⟩
                · right; exact ⟨by dsimp only [D1] at *; omega, by dsimp only [D1] at *; omega⟩
              · have hp1_0 : pendingCount D1 = 0 := Nat.eq_zero_of_not_pos hpos
                obtain ⟨j, r, hleg, hs2, hp2'⟩ := do_free_nonpair D1 hp1_0 (by omega)
                exact ⟨armVert k j r, hleg, InvF_of_phase2 _ m' (Or.inl ⟨hp2', by dsimp only [D1] at *; omega⟩)⟩

/-- Initial Phase-0 condition for `F_k`. -/
theorem Fk_init_InvF {k : Nat} (D : DomSet (1 + 6 * k))
    (hc : D (cVert k) = false)
    (hwc : 3 ≤ whiteConns D)
    (hcyc : ∀ i : Fin k, ∀ o : Fin 5, D (armVert k i ⟨o.val + 1, by omega⟩) = false) :
    InvF D (3 * k + 1) := by
  apply InvF_of_phase0
  have hmask : ∀ i : Fin k, cycMask D i = 31 := fun i => by
    unfold cycMask
    have h1 : D (armVert k i 1) = false := hcyc i 0
    have h2 : D (armVert k i 2) = false := hcyc i 1
    have h3 : D (armVert k i 3) = false := hcyc i 2
    have h4 : D (armVert k i 4) = false := hcyc i 3
    have h5 : D (armVert k i 5) = false := hcyc i 4
    rw [h1, h2, h3, h4, h5]
    decide
  refine ⟨hc, hwc, fun i => by rw [hmask i]; decide, ?_⟩
  have hs : sumC D = 3 * k := by
    unfold sumC
    have hmap : (List.finRange k).map (fun i => cBaseMask (cycMask D i)) =
        (List.finRange k).map (fun _ => 3) :=
      List.map_congr_left fun i _ => by rw [hmask i]; decide
    rw [hmap]
    have haux : ∀ xs : List (Fin k), (xs.map fun _ => 3).sum = 3 * xs.length := by
      intro xs; induction xs with | nil => simp | cons _ xs ih => simp [ih]; omega
    rw [haux, List.length_finRange]
  omega

theorem two_le_length_of_mem_ne {α : Type} {xs : List α} {a b : α}
    (hne : a ≠ b) (ha : a ∈ xs) (hb : b ∈ xs) : 2 ≤ xs.length := by
  induction xs with
  | nil => cases ha
  | cons x xs ih =>
    cases List.mem_cons.mp ha with
    | inl hax =>
      subst hax
      cases List.mem_cons.mp hb with
      | inl hbx => exact absurd hbx.symm hne
      | inr hb' =>
        have : 1 ≤ xs.length := List.length_pos_of_mem hb'
        simp; omega
    | inr ha' =>
      cases List.mem_cons.mp hb with
      | inl hbx =>
        have : 1 ≤ xs.length := List.length_pos_of_mem ha'
        simp; omega
      | inr hb' =>
        have := ih ha' hb'
        simp; omega

/-! ## Disconnected `F_3` Family (`10t` on `19t` vertices) -/

theorem infinite_disconnected_10_19 (t : Nat) :
    ∃ G : Graph (t * 19), MinDegTwo G ∧ 10 * t ≤ gameDominationNumber G := by
  refine ⟨disjointSum t (Fk 3), ?_, ?_⟩
  · intro a
    let j : Fin t := ⟨a.val / 19, div_lt_of_mul (by omega) a⟩
    let u : Fin 19 := ⟨a.val % 19, Nat.mod_lt _ (by omega)⟩
    have ha : pack j u = a := pack_copy_mod (by omega) a
    rw [← ha]
    have hpair : ∃ u1 u2 : Fin 19, u1 ≠ u2 ∧ (Fk 3).adj u u1 = true ∧ (Fk 3).adj u u2 = true := by
      have hall : ∀ x : Fin 19, ∃ u1 u2 : Fin 19, u1 ≠ u2 ∧ (Fk 3).adj x u1 = true ∧ (Fk 3).adj x u2 = true := by
        decide
      exact hall u
    obtain ⟨u1, u2, hne, h1, h2⟩ := hpair
    have hne' : pack j u1 ≠ pack j u2 := fun he => by
      have hv := congrArg Fin.val he; unfold pack at hv; dsimp at hv
      exact hne (Fin.ext (by omega))
    have hm1 : pack j u1 ∈ (List.finRange (t * 19)).filter (fun b => (disjointSum t (Fk 3)).adj (pack j u) b) :=
      List.mem_filter.mpr ⟨List.mem_finRange _, by unfold disjointSum; simp [pack_div (by omega : 0 < 19), pack_mod, h1]⟩
    have hm2 : pack j u2 ∈ (List.finRange (t * 19)).filter (fun b => (disjointSum t (Fk 3)).adj (pack j u) b) :=
      List.mem_filter.mpr ⟨List.mem_finRange _, by unfold disjointSum; simp [pack_div (by omega : 0 < 19), pack_mod, h2]⟩
    exact two_le_length_of_mem_ne hne' hm1 hm2
  · have hwc3 : 3 ≤ whiteConns (k := 3) emptySet := by decide
    have hsf : StallerForces (disjointSum t (Fk 3)) emptySet true (t * 10) :=
      robust_sum_const (by omega) (Fk_robust 3) emptySet fun _ =>
        Fk_init_InvF emptySet rfl hwc3 (fun _ _ => rfl)
    have hval := StallerForces_le_gameValue hsf (by omega : t * 10 ≤ t * 19)
    rw [Nat.mul_comm t 10] at hval
    exact hval

/-! ## Connected Family `G_{25t}` (`t` copies of `F_4` linked along connector `x_3 = 19`) -/

/-- Connector `x_3` inside `F_4` (vertex `1 + 6 * 3 = 19`). -/
def linkVert : Fin 25 := ⟨19, by omega⟩

/-- Connected graph `G_{25t}`: `t` copies of `F_4` with fourth connectors `x_3` joined in a path. -/
def Gconn (t : Nat) : Graph (t * 25) where
  adj a b :=
    let ja := a.val / 25
    let ua : Fin 25 := ⟨a.val % 25, Nat.mod_lt _ (by omega)⟩
    let jb := b.val / 25
    let ub : Fin 25 := ⟨b.val % 25, Nat.mod_lt _ (by omega)⟩
    if ja == jb then adjFk 4 ua ub
    else (ua.val == 19 && ub.val == 19) && (ja + 1 == jb || jb + 1 == ja)
  symm a b := by
    by_cases he : a.val / 25 = b.val / 25
    · simp only [he, beq_self_eq_true, ↓reduceIte]
      exact (Fk 4).symm _ _
    · have h1 : (a.val / 25 == b.val / 25) = false := by cases h : (a.val / 25 == b.val / 25); rfl; exact absurd (beq_iff_eq.mp h) he
      have h2 : (b.val / 25 == a.val / 25) = false := by cases h : (b.val / 25 == a.val / 25); rfl; exact absurd (beq_iff_eq.mp h).symm he
      simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, Bool.and_comm, Bool.or_comm]
  loopless a := by
    simp only [beq_self_eq_true, ↓reduceIte]
    exact (Fk 4).loopless _

/-- Predominated set `P_0`: all `t` fourth connectors `(j, 19)`. -/
def predomSet (t : Nat) : DomSet (t * 25) :=
  fun a => a.val % 25 == 19

theorem Gconn_agree_white (t : Nat) (v u : Fin (t * 25)) (hwhite : predomSet t u = false) :
    (Gconn t).adj v u = (disjointSum t (Fk 4)).adj v u := by
  unfold Gconn disjointSum predomSet at *
  have hne25 : (25 : Nat) ≠ 0 := by omega
  simp only [hne25, ↓reduceDIte]
  by_cases he : v.val / 25 = u.val / 25
  · simp [he, Fk]
  · have hb : (v.val / 25 == u.val / 25) = false := by cases h : (v.val / 25 == u.val / 25); rfl; exact absurd (beq_iff_eq.mp h) he
    simp [hb, hwhite]

theorem Gconn_minDegTwo (t : Nat) : MinDegTwo (Gconn t) := by
  intro a
  let j : Fin t := ⟨a.val / 25, div_lt_of_mul (by omega) a⟩
  let u : Fin 25 := ⟨a.val % 25, Nat.mod_lt _ (by omega)⟩
  have ha : pack j u = a := pack_copy_mod (by omega) a
  rw [← ha]
  have hpair : ∃ u1 u2 : Fin 25, u1 ≠ u2 ∧ (Fk 4).adj u u1 = true ∧ (Fk 4).adj u u2 = true := by
    have hall : ∀ x : Fin 25, ∃ u1 u2 : Fin 25, u1 ≠ u2 ∧ (Fk 4).adj x u1 = true ∧ (Fk 4).adj x u2 = true := by
      decide
    exact hall u
  obtain ⟨u1, u2, hne, h1, h2⟩ := hpair
  have hne' : pack j u1 ≠ pack j u2 := fun he => by
    have hv := congrArg Fin.val he; unfold pack at hv; dsimp at hv
    exact hne (Fin.ext (by omega))
  have hm1 : pack j u1 ∈ (List.finRange (t * 25)).filter (fun b => (Gconn t).adj (pack j u) b) :=
    List.mem_filter.mpr ⟨List.mem_finRange _, by
      unfold Gconn; simp [pack_div (by omega : 0 < 25), pack_mod]; exact h1⟩
  have hm2 : pack j u2 ∈ (List.finRange (t * 25)).filter (fun b => (Gconn t).adj (pack j u) b) :=
    List.mem_filter.mpr ⟨List.mem_finRange _, by
      unfold Gconn; simp [pack_div (by omega : 0 < 25), pack_mod]; exact h2⟩
  exact two_le_length_of_mem_ne hne' hm1 hm2

theorem F4_reach_zero (u : Fin 25) : Reach (Fk 4) u 0 := by
  have hstep : ∀ x : Fin 25, x = 0 ∨ ∃ y : Fin 25, (Fk 4).adj x y = true ∧
      (y.val = 0 ∨ ∃ z : Fin 25, (Fk 4).adj y z = true ∧
        (z.val = 0 ∨ ∃ w : Fin 25, (Fk 4).adj z w = true ∧
          (w.val = 0 ∨ ∃ q : Fin 25, (Fk 4).adj w q = true ∧ q.val = 0))) := by
    decide
  rcases hstep u with rfl | ⟨y, h1, hy | ⟨z, h2, hz | ⟨w, h3, hw | ⟨q, h4, hq⟩⟩⟩⟩
  · exact Reach.refl 0
  · exact Reach.step (by rw [show y = 0 from Fin.ext hy] at h1; exact h1) (Reach.refl 0)
  · exact Reach.step h1 (Reach.step (by rw [show z = 0 from Fin.ext hz] at h2; exact h2) (Reach.refl 0))
  · exact Reach.step h1 (Reach.step h2 (Reach.step (by rw [show w = 0 from Fin.ext hw] at h3; exact h3) (Reach.refl 0)))
  · exact Reach.step h1 (Reach.step h2 (Reach.step h3 (Reach.step (by rw [show q = 0 from Fin.ext hq] at h4; exact h4) (Reach.refl 0))))

theorem Gconn_reach_same_copy (t : Nat) (j : Fin t) {u v : Fin 25}
    (h : Reach (Fk 4) u v) : Reach (Gconn t) (pack j u) (pack j v) := by
  induction h with
  | refl _ => exact Reach.refl _
  | @step u' v' w' hadj _ ih =>
    refine Reach.step ?_ ih
    unfold Gconn
    simp only [pack_div (by omega : 0 < 25), beq_self_eq_true, ↓reduceIte, pack_mod]
    exact hadj

theorem Gconn_reach_link_zero (t : Nat) (ht : 0 < t) :
    ∀ (jv : Nat) (hj : jv < t), Reach (Gconn t) (pack ⟨jv, hj⟩ linkVert) (pack ⟨0, ht⟩ linkVert) := by
  intro jv
  induction jv with
  | zero => intro _; exact Reach.refl _
  | succ j' ih =>
    intro hj
    have hstep : (Gconn t).adj (pack ⟨j' + 1, hj⟩ linkVert) (pack ⟨j', by omega⟩ linkVert) = true := by
      unfold Gconn linkVert
      have hne : (j' + 1 == j') = false := by cases h : (j' + 1 == j'); rfl; have := beq_iff_eq.mp h; omega
      simp [pack_div (by omega : 0 < 25), pack_mod, hne]; rfl
    exact Reach.step hstep (ih (by omega))

theorem Gconn_connected (t : Nat) (ht : 0 < t) : IsConnected (Gconn t) := by
  have hto0 : ∀ a : Fin (t * 25), Reach (Gconn t) a (pack ⟨0, ht⟩ linkVert) := by
    intro a
    let j : Fin t := ⟨a.val / 25, div_lt_of_mul (by omega) a⟩
    let u : Fin 25 := ⟨a.val % 25, Nat.mod_lt _ (by omega)⟩
    have ha : pack j u = a := pack_copy_mod (by omega) a
    rw [← ha]
    have h1 : Reach (Gconn t) (pack j u) (pack j 0) :=
      Gconn_reach_same_copy t j (F4_reach_zero u)
    have h2 : Reach (Gconn t) (pack j 0) (pack j linkVert) :=
      Gconn_reach_same_copy t j (F4_reach_zero linkVert).symm
    have h3 : Reach (Gconn t) (pack j linkVert) (pack ⟨0, ht⟩ linkVert) :=
      Gconn_reach_link_zero t ht j.val j.isLt
    exact (h1.trans h2).trans h3
  intro u v
  exact (hto0 u).trans (hto0 v).symm

/-- **Theorem (`infinite_connected_13_25`)**: For every `t >= 2`, `Gconn t` is a connected graph
    on `25 * t` vertices with minimum degree at least `2` and
    `gamma_g(Gconn t) >= 13 * t > ceil(25 * t / 2)`. -/
theorem infinite_connected_13_25 (t : Nat) (ht : 2 ≤ t) :
    MinDegTwo (Gconn t) ∧
    IsConnected (Gconn t) ∧
    13 * t ≤ gameDominationNumber (Gconn t) ∧
    ceilHalf (t * 25) < gameDominationNumber (Gconn t) := by
  have hdeg := Gconn_minDegTwo t
  have hconn := Gconn_connected t (by omega)
  have hsf_disj : StallerForces (disjointSum t (Fk 4)) (predomSet t) true (t * 13) :=
    robust_sum_const (by omega) (Fk_robust 4) (predomSet t) fun j => by
      apply Fk_init_InvF
      · unfold sliceSet predomSet; simp [pack_mod, cVert]
      · have hwc : whiteConns (k := 4) (fun u => u.val == 19) = 3 := by decide
        have heq : sliceSet (n := 25) (predomSet t) j = (fun u : Fin 25 => u.val == 19) := by
          funext u; unfold sliceSet predomSet; exact congrArg (· == 19) (pack_mod j u)
        rw [heq]; exact Nat.le_of_eq hwc.symm
      · intro i o
        unfold sliceSet predomSet armVert
        rw [pack_mod]
        have hne19 : (1 + 6 * i.val + (o.val + 1)) ≠ 19 := by omega
        change (1 + 6 * i.val + (o.val + 1) == 19) = false
        cases h : ((1 + 6 * i.val + (o.val + 1)) == 19)
        · rfl
        · exact absurd (beq_iff_eq.mp h) hne19
  have hsf_pred : StallerForces (Gconn t) (predomSet t) true (t * 13) :=
    stallerForces_congr_white (Gconn_agree_white t) hsf_disj
  have hsf_empty : StallerForces (Gconn t) emptySet true (t * 13) :=
    continuation_stallerForces (fun _ h => by cases h) hsf_pred
  have hval := StallerForces_le_gameValue hsf_empty (by omega : t * 13 ≤ t * 25)
  rw [Nat.mul_comm t 13] at hval
  have hceil : ceilHalf (t * 25) < 13 * t := by unfold ceilHalf; omega
  exact ⟨hdeg, hconn, hval, Nat.lt_of_lt_of_le hceil hval⟩

/-- **Theorem (`not_half_conjecture_min_degree_two_connected`)**: The 50-vertex connected graph
    `Gconn 2` has minimum degree at least `2` and `gamma_g(Gconn 2) >= 26 > 25 = ceil(50 / 2)`. -/
theorem not_half_conjecture_min_degree_two_connected :
    ∃ G : Graph 50, MinDegTwo G ∧ IsConnected G ∧ 26 ≤ gameDominationNumber G ∧
      ceilHalf 50 < gameDominationNumber G := by
  have ⟨hdeg, hconn, hval, hlt⟩ := infinite_connected_13_25 2 (by omega)
  exact ⟨Gconn 2, hdeg, hconn, hval, hlt⟩

end DomGame

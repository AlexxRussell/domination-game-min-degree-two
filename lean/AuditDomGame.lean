module

public import DomGame.Defs
public import DomGame.H13
public import DomGame.Arms

/-!
# AuditDomGame: Unfolded Specification Checks and Sanity Controls

Verifies zero shadowing, exact match to `Arxiv/2010.14273/DominationGame.lean`,
sanity values on `K_3` (`gamma_g = 1`) and `C_5` (`gamma_g = 3`),
and prints axioms for all main disproof theorems.
-/

@[expose] public section

namespace AuditDomGame

open DomGame

/-- Unfolded game-value specification matching `Arxiv/2010.14273/DominationGame.lean`. -/
theorem audit_gameValue_zero {n : Nat} (G : Graph n) (t : Bool) (D : DomSet n) :
    gameValue G 0 t D = 0 := rfl

theorem audit_gameValue_univ {n : Nat} (G : Graph n) (k : Nat) (t : Bool) (D : DomSet n)
    (hD : D = univSet) : gameValue G (k + 1) t D = 0 := by
  unfold gameValue
  rw [(isUniv_eq_true_iff D).mpr hD]
  simp

theorem audit_gameDominationNumber_unfolded {n : Nat} (G : Graph n) :
    gameDominationNumber G = gameValue G n true (fun _ => false) := rfl

theorem audit_ceilHalf_exact (n : Nat) :
    n ≤ 2 * ceilHalf n ∧ 2 * ceilHalf n ≤ n + 1 :=
  ceilHalf_spec n

/-- Sanity control 1: complete graph `K_3` has `gamma_g(K_3) = 1`. -/
def K3 : Graph 3 where
  adj u v := u != v
  symm u v := by revert u v; decide
  loopless v := by revert v; decide

theorem audit_K3_gameDom : gameDominationNumber K3 = 1 := by decide

/-- Sanity control 2: 5-cycle `C_5` has `gamma_g(C_5) = 3`. -/
def C5 : Graph 5 where
  adj u v := (u.val + 1) % 5 == v.val || (v.val + 1) % 5 == u.val
  symm u v := by revert u v; decide
  loopless v := by revert v; decide

theorem audit_C5_gameDom : gameDominationNumber C5 = 3 := by decide

/-- Main exported theorems (fully unfolded types). -/
theorem audit_not_half_conjecture_min_degree_two :
    ∃ G : Graph 26,
      (∀ v : Fin 26, 2 ≤ ((List.finRange 26).filter (fun u => G.adj v u)).length) ∧
      14 ≤ gameValue G 26 true (fun _ => false) ∧
      ceilHalf 26 < gameValue G 26 true (fun _ => false) :=
  DomGame.not_half_conjecture_min_degree_two

theorem audit_infinite_disconnected_7_13 (k : Nat) (hk : 1 ≤ k) :
    ∃ G : Graph (k * 13),
      (∀ v : Fin (k * 13), 2 ≤ ((List.finRange (k * 13)).filter (fun u => G.adj v u)).length) ∧
      7 * k ≤ gameValue G (k * 13) true (fun _ => false) :=
  ⟨disjointSum k H13, DomGame.infinite_disconnected_7_13 k hk⟩

theorem audit_infinite_disconnected_10_19 (t : Nat) :
    ∃ G : Graph (t * 19),
      (∀ v : Fin (t * 19), 2 ≤ ((List.finRange (t * 19)).filter (fun u => G.adj v u)).length) ∧
      10 * t ≤ gameValue G (t * 19) true (fun _ => false) :=
  DomGame.infinite_disconnected_10_19 t

theorem audit_not_half_conjecture_min_degree_two_connected :
    ∃ G : Graph 50,
      (∀ v : Fin 50, 2 ≤ ((List.finRange 50).filter (fun u => G.adj v u)).length) ∧
      (∀ u v : Fin 50, Reach G u v) ∧
      26 ≤ gameValue G 50 true (fun _ => false) ∧
      ceilHalf 50 < gameValue G 50 true (fun _ => false) :=
  DomGame.not_half_conjecture_min_degree_two_connected

theorem audit_infinite_connected_13_25 (t : Nat) (ht : 2 ≤ t) :
    ∃ G : Graph (t * 25),
      (∀ v : Fin (t * 25), 2 ≤ ((List.finRange (t * 25)).filter (fun u => G.adj v u)).length) ∧
      (∀ u v : Fin (t * 25), Reach G u v) ∧
      13 * t ≤ gameValue G (t * 25) true (fun _ => false) ∧
      ceilHalf (t * 25) < gameValue G (t * 25) true (fun _ => false) :=
  ⟨Gconn t, DomGame.infinite_connected_13_25 t ht⟩

end AuditDomGame

#print axioms DomGame.not_half_conjecture_min_degree_two
#print axioms DomGame.infinite_disconnected_7_13
#print axioms DomGame.infinite_disconnected_10_19
#print axioms DomGame.not_half_conjecture_min_degree_two_connected
#print axioms DomGame.infinite_connected_13_25
#print axioms AuditDomGame.audit_K3_gameDom
#print axioms AuditDomGame.audit_C5_gameDom
#print axioms AuditDomGame.audit_not_half_conjecture_min_degree_two
#print axioms AuditDomGame.audit_infinite_disconnected_7_13
#print axioms AuditDomGame.audit_infinite_disconnected_10_19
#print axioms AuditDomGame.audit_not_half_conjecture_min_degree_two_connected
#print axioms AuditDomGame.audit_infinite_connected_13_25

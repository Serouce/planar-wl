module

public import Mathlib.Analysis.InnerProductSpace.PiL2

public section

/-!
# A full PDD counterexample on the Euclidean plane

Source of the problem: Widdowson and Kurlin, arXiv:2108.04798v4,
Definition 3.1 and Conjecture 5.2. The claim concerns m = 10 and k = 9.
The only placeholder in this module is intentional. Comparator checks the
corresponding theorem in the separate Solution module.
-/

/-- Two injectively indexed planar sets have the same full distance rows
with multiplicities and admit no distance-preserving bijection.

The permutation σ matches row roots. Each row may choose its own τ.
Deleting the identified self-entry leaves nine matched neighbours.
Equal rows therefore occur equally often and carry equal PDD weights.
Any isometry would give a single permutation ρ preserving every distance.
This is an existence statement. It does not assert minimality. -/
theorem wk52_counterexample :
    ∃ X Y : Fin 10 → EuclideanSpace ℝ (Fin 2),
      Function.Injective X ∧ Function.Injective Y ∧
      (∃ σ : Equiv.Perm (Fin 10),
        ∀ i : Fin 10, ∃ τ : Equiv.Perm (Fin 10),
          τ i = σ i ∧
          ∀ j : Fin 10, dist (X i) (X j) = dist (Y (σ i)) (Y (τ j))) ∧
      ¬ (∃ ρ : Equiv.Perm (Fin 10),
          ∀ i j : Fin 10, dist (X i) (X j) = dist (Y (ρ i)) (Y (ρ j))) := by
  sorry

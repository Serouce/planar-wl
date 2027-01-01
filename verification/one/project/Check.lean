module

import Solution

-- A local check of the proved module, separate from Comparator.
#check wk52_counterexample
#print axioms wk52_counterexample

example :
    ∃ X Y : Fin 10 → EuclideanSpace ℝ (Fin 2),
      Function.Injective X ∧ Function.Injective Y ∧
      (∃ σ : Equiv.Perm (Fin 10),
        ∀ i : Fin 10, ∃ τ : Equiv.Perm (Fin 10),
          τ i = σ i ∧
          ∀ j : Fin 10, dist (X i) (X j) = dist (Y (σ i)) (Y (τ j))) ∧
      ¬ (∃ ρ : Equiv.Perm (Fin 10),
          ∀ i j : Fin 10, dist (X i) (X j) = dist (Y (ρ i)) (Y (ρ j))) := by
  exact wk52_counterexample

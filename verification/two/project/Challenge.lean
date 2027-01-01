module

public import Mathlib.Analysis.InnerProductSpace.PiL2

public section

/-!
# Two rounds of geometric vertex refinement in the real plane

Complete graph, constant initial colors, all distances including self.
R is the first color. C is the second color. Both retain multiplicities.
Congruence means a single simultaneous distance-preserving relabeling.
The pointed result requires a noncentral source anchor only.
Two reference placeholders are intentional. The proof must never import this file.
-/

theorem wl2_pointed :
    ∀ (m : ℕ) (X Y : Fin m → EuclideanSpace ℝ (Fin 2)) (a b : Fin m),
    Function.Injective X → Function.Injective Y →
    X a ≠ (m : ℝ)⁻¹ • ∑ i, X i →
    let R := fun (P : Fin m → EuclideanSpace ℝ (Fin 2)) (i : Fin m) =>
      (Finset.univ : Finset (Fin m)).val.map fun j => dist (P i) (P j)
    let C := fun (P : Fin m → EuclideanSpace ℝ (Fin 2)) (i : Fin m) =>
      (R P i, (Finset.univ : Finset (Fin m)).val.map fun j => (dist (P i) (P j), R P j))
    C X a = C Y b →
      ∃ e : Equiv.Perm (Fin m), e a = b ∧
        ∀ i j, dist (X i) (X j) = dist (Y (e i)) (Y (e j)) := by
  sorry

theorem wl2_complete :
    ∀ (m : ℕ) (X Y : Fin m → EuclideanSpace ℝ (Fin 2)),
    Function.Injective X → Function.Injective Y →
    let R := fun (P : Fin m → EuclideanSpace ℝ (Fin 2)) (i : Fin m) =>
      (Finset.univ : Finset (Fin m)).val.map fun j => dist (P i) (P j)
    let C := fun (P : Fin m → EuclideanSpace ℝ (Fin 2)) (i : Fin m) =>
      (R P i, (Finset.univ : Finset (Fin m)).val.map fun j => (dist (P i) (P j), R P j))
    (Finset.univ : Finset (Fin m)).val.map (C X) =
      (Finset.univ : Finset (Fin m)).val.map (C Y) →
      ∃ e : Equiv.Perm (Fin m),
        ∀ i j, dist (X i) (X j) = dist (Y (e i)) (Y (e j)) := by
  sorry

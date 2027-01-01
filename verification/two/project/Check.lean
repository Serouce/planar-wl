module

public import Solution

#check wl2_pointed
#print axioms wl2_pointed
example :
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
  exact wl2_pointed

#check wl2_complete
#print axioms wl2_complete
example :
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
  exact wl2_complete

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section

/-!
# The arithmetic example on page 25

Indices start at zero. All finite certificates below use only integer
arithmetic. The bridge to Euclidean distances is proved for arbitrary
integer coordinates in the specified basis.
-/

namespace WK52

/-- Coordinates in the basis (1,0), (1/2,√3/2), in printed row order. -/
def xCoeff : Fin 10 → ℤ × ℤ :=
  ![(1,-2), (1,1), (-2,1), (3,0), (-3,3), (0,-3), (1,0), (-1,0), (-2,2), (2,-2)]

def yCoeff : Fin 10 → ℤ × ℤ :=
  ![(1,-2), (1,1), (-2,1), (-3,0), (3,-3), (0,3), (-1,0), (1,0), (2,-2), (-2,2)]

noncomputable def point (p : ℤ × ℤ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(p.1 : ℝ) + (p.2 : ℝ) / 2, (p.2 : ℝ) * Real.sqrt 3 / 2]

noncomputable def X (i : Fin 10) := point (xCoeff i)
noncomputable def Y (i : Fin 10) := point (yCoeff i)

/-- Integer quadratic form on the displacement in the oblique basis. -/
def q (p r : ℤ × ℤ) : ℤ :=
  let a := p.1 - r.1
  let b := p.2 - r.2
  a*a + a*b + b*b

theorem dist_sq (p r : ℤ × ℤ) :
    dist (point p) (point r) ^ 2 = (q p r : ℝ) := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq,
    sq_abs, sq_abs]
  change ((p.1 : ℝ) + (p.2 : ℝ) / 2 - ((r.1 : ℝ) + (r.2 : ℝ) / 2)) ^ 2 +
    ((p.2 : ℝ) * Real.sqrt 3 / 2 - (r.2 : ℝ) * Real.sqrt 3 / 2) ^ 2 = (q p r : ℝ)
  rw [show (p.2 : ℝ) * Real.sqrt 3 / 2 - (r.2 : ℝ) * Real.sqrt 3 / 2 =
    ((p.2 : ℝ) - (r.2 : ℝ)) / 2 * Real.sqrt 3 by ring, mul_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  simp only [q, Int.cast_add, Int.cast_mul, Int.cast_sub]
  ring

theorem dist_iff (p r u v : ℤ × ℤ) :
    dist (point p) (point r) = dist (point u) (point v) ↔ q p r = q u v := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_sq, dist_sq, Int.cast_inj]

private theorem injective_of_zero (c : Fin 10 → ℤ × ℤ)
    (hz : ∀ i j, q (c i) (c j) = 0 → i = j) :
    Function.Injective (fun i => point (c i)) := by
  intro i j hij
  apply hz
  have h := dist_sq (c i) (c j)
  change point (c i) = point (c j) at hij
  rw [hij, dist_self, zero_pow (by decide : 2 ≠ 0)] at h
  exact_mod_cast h.symm

theorem X_injective : Function.Injective X := by
  apply injective_of_zero xCoeff
  decide +kernel

theorem Y_injective : Function.Injective Y := by
  apply injective_of_zero yCoeff
  decide +kernel

/-- The row centres match identically. The listed transpositions only act
on the column indices of the indicated row. -/
def columns : Fin 10 → Equiv.Perm (Fin 10) :=
  ![Equiv.swap 4 5 * Equiv.swap 8 9,
    Equiv.swap 3 5 * Equiv.swap 6 7,
    Equiv.swap 3 4 * Equiv.swap 6 7 * Equiv.swap 8 9,
    Equiv.swap 1 2, Equiv.swap 0 2, Equiv.swap 0 1,
    Equiv.swap 1 2, Equiv.swap 1 2, Equiv.swap 0 2, Equiv.swap 0 2]

theorem row_certificate : ∀ i : Fin 10, columns i i = i ∧
    ∀ j : Fin 10, q (xCoeff i) (xCoeff j) = q (yCoeff i) (yCoeff (columns i j)) := by
  decide +kernel

/-- No entry in a specified row has either of two specified values. -/
abbrev Avoids (c : Fin 10 → ℤ × ℤ) (i : Fin 10) (a b : ℤ) : Prop :=
  ∀ j : Fin 10, q (c i) (c j) ≠ a ∧ q (c i) (c j) ≠ b

private theorem transport (ρ : Equiv.Perm (Fin 10))
    (h : ∀ i j, q (xCoeff i) (xCoeff j) = q (yCoeff (ρ i)) (yCoeff (ρ j)))
    (i : Fin 10) (a b : ℤ) (hx : Avoids xCoeff i a b) :
    Avoids yCoeff (ρ i) a b := by
  intro k
  obtain ⟨j, rfl⟩ := ρ.surjective k
  rw [← h i j]
  exact hx j

/-- In Y only row 1 avoids both 13 and 16, and only row 3 avoids
both 1 and 13. These two forced images contradict the edge length. -/
theorem no_global :
    ¬ (∃ ρ : Equiv.Perm (Fin 10),
        ∀ i j : Fin 10, dist (X i) (X j) = dist (Y (ρ i)) (Y (ρ j))) := by
  rintro ⟨ρ, hρ⟩
  have h : ∀ i j, q (xCoeff i) (xCoeff j) = q (yCoeff (ρ i)) (yCoeff (ρ j)) :=
    fun i j => (dist_iff _ _ _ _).mp (hρ i j)
  have uniqueP : ∀ i, Avoids yCoeff i 13 16 → i = 1 := by decide +kernel
  have uniqueQ : ∀ i, Avoids yCoeff i 1 13 → i = 3 := by decide +kernel
  have hp := uniqueP _ (transport ρ h 1 13 16 (by decide +kernel))
  have hq := uniqueQ _ (transport ρ h 3 1 13 (by decide +kernel))
  have edge := h 1 3
  rw [hp, hq] at edge
  have left : q (xCoeff 1) (xCoeff 3) = 3 := by decide +kernel
  have right : q (yCoeff 1) (yCoeff 3) = 21 := by decide +kernel
  rw [left, right] at edge
  exact (by decide : (3 : ℤ) ≠ 21) edge

/-- All four clauses for the two specific clouds printed on page 25. -/
theorem page25 :
    Function.Injective X ∧ Function.Injective Y ∧
    (∃ σ : Equiv.Perm (Fin 10),
      ∀ i : Fin 10, ∃ τ : Equiv.Perm (Fin 10),
        τ i = σ i ∧
        ∀ j : Fin 10, dist (X i) (X j) = dist (Y (σ i)) (Y (τ j))) ∧
    ¬ (∃ ρ : Equiv.Perm (Fin 10),
        ∀ i j : Fin 10, dist (X i) (X j) = dist (Y (ρ i)) (Y (ρ j))) := by
  refine ⟨X_injective, Y_injective, ?_, no_global⟩
  refine ⟨Equiv.refl _, fun i => ⟨columns i, (row_certificate i).1, ?_⟩⟩
  intro j
  exact (dist_iff _ _ _ _).mpr ((row_certificate i).2 j)

end WK52

/-- Counterexample to planar full PDD reconstruction for ten points. -/
theorem wk52_counterexample :
    ∃ X Y : Fin 10 → EuclideanSpace ℝ (Fin 2),
      Function.Injective X ∧ Function.Injective Y ∧
      (∃ σ : Equiv.Perm (Fin 10),
        ∀ i : Fin 10, ∃ τ : Equiv.Perm (Fin 10),
          τ i = σ i ∧
          ∀ j : Fin 10, dist (X i) (X j) = dist (Y (σ i)) (Y (τ j))) ∧
      ¬ (∃ ρ : Equiv.Perm (Fin 10),
          ∀ i j : Fin 10, dist (X i) (X j) = dist (Y (ρ i)) (Y (ρ j))) := by
  exact ⟨WK52.X, WK52.Y, WK52.page25⟩

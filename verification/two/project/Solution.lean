module

public import Matching
public import Coords

@[expose] public section
noncomputable section
namespace WL

variable {m : ℕ}

def row (X : Fin m → E) (i : Fin m) :=
  (Finset.univ : Finset (Fin m)).val.map fun j => dist (X i) (X j)

def color (X : Fin m → E) (i : Fin m) :=
  (row X i, (Finset.univ : Finset (Fin m)).val.map fun j => (dist (X i) (X j), row X j))

theorem same_frame_side {u v p q : Pt}
    (a : rad u = rad v) (b : rad p = rad q) (d : sq u p = sq v q) :
    frame v q = frame u p ∨ frame v q = flipP (frame u p) := by
  have fst : (frame v q).1 = (frame u p).1 := by
    change ip v q = ip u p
    unfold rad ip sq at *
    linarith
  have t : rad (frame v q) = rad (frame u p) := by rw [frame_rad, frame_rad, a, b]
  unfold rad ip at t
  rw [fst] at t
  have snd : (frame v q).2 ^ 2 = (frame u p).2 ^ 2 := by linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp snd with h|h
  · exact .inl (Prod.ext fst h)
  · exact .inr (Prod.ext fst h)

theorem align_centered {U V : Fin m → Pt} (a : Fin m)
    (hu : Function.Injective U) (hv : Function.Injective V)
    (su : ∑ i, U i = 0) (sv : ∑ i, V i = 0) (nz : U a ≠ 0)
    (hr : Rows U V) (hd : ∀ i, sq (U a) (U i) = sq (V a) (V i)) :
    ∃ e : Equiv.Perm (Fin m), e a = a ∧ ∀ i j, sq (U i) (U j) = sq (V (e i)) (V (e j)) := by
  have r := radii a su sv (fun i => hr i id)
  let P := fun i => frame (U a) (U i)
  let Q := fun i => frame (V a) (V i)
  have nu := rad_ne nz
  have nv : rad (V a) ≠ 0 := by rw [← r a]; exact nu
  have hp : Function.Injective P := (frame_inj nu).comp hu
  have hq : Function.Injective Q := (frame_inj nv).comp hv
  have hw : Within P Q := fun i => same_frame_side (r a) (r i) (hd i)
  have hs : Rows P Q := by
    intro i f
    simp only [P, Q, frame_sq, r a]
    exact hr i (fun z => f (rad (V a) * z))
  obtain ⟨e, he⟩ := alignment hp hq hw hs
  have ha : flipP (P a) = P a := by
    simp only [P, frame, flipP, Prod.mk.injEq]; exact ⟨trivial, by ring⟩
  have qa : Q a = P a := (hw a).elim id (fun h => h.trans ha)
  refine ⟨e, hq ?_, ?_⟩
  · rw [qa]
    exact he.elim (fun h => h a) (fun h => (h a).trans ha)
  · intro i j
    have eq : sq (P i) (P j) = sq (Q (e i)) (Q (e j)) := by
      rcases he with h|h <;> rw [h i, h j]
      exact (sq_flip _ _).symm
    simp only [P, Q, frame_sq, r a] at eq
    exact mul_left_cancel₀ nv eq

theorem match_rows (X Y : Fin m → E) (σ : Equiv.Perm (Fin m))
    (h : ∀ i, row X i = row Y (σ i)) : Rows (centered X) (centered Y ∘ σ) := by
  intro i f
  obtain ⟨τ, ht⟩ := pairUp (fun j => dist (X i) (X j)) (fun j => dist (Y (σ i)) (Y j)) (h i)
  simp only [Function.comp_apply, center_sq, ht]
  exact (Equiv.sum_comp τ (fun j => f (dist (Y (σ i)) (Y j) ^ 2))).trans
    (Equiv.sum_comp σ (fun j => f (dist (Y (σ i)) (Y j) ^ 2))).symm

end WL

open WL

/-- One second-round color at a noncentral anchor determines the pointed metric space. -/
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
  intro m X Y a b hx hy hcent
  change color X a = color Y b → _
  intro h
  obtain ⟨σ, hs⟩ := pairUp (fun i => (dist (X a) (X i), row X i))
    (fun j => (dist (Y b) (Y j), row Y j)) (congrArg Prod.snd h)
  have hd (i) := (Prod.mk.inj (hs i)).1
  have hr (i) := (Prod.mk.inj (hs i)).2
  have ha : σ a = b := by
    have t := hd a
    rw [dist_self] at t
    exact hy (dist_eq_zero.mp t.symm).symm
  have nz : centered X a ≠ 0 := by
    intro e
    apply hcent
    exact sub_eq_zero.mp (xy_inj (e.trans (map_zero xy).symm))
  have z : ∑ i, (centered Y ∘ σ) i = 0 :=
    (Equiv.sum_comp σ (centered Y)).trans (center_sum b Y)
  have d (i) : sq (centered X a) (centered X i) =
      sq ((centered Y ∘ σ) a) ((centered Y ∘ σ) i) := by
    simp only [Function.comp_apply, center_sq, ha, hd]
  obtain ⟨e, ea, he⟩ := align_centered a (center_inj hx) ((center_inj hy).comp σ.injective)
    (center_sum a X) z nz (match_rows X Y σ hr) d
  refine ⟨e.trans σ, by simp [ea, ha], ?_⟩
  intro i j
  have eq := he i j
  simp only [Function.comp_apply, center_sq] at eq
  exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp eq

/-- The multiset of second-round colors is complete, also for zero or one vertex. -/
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
  intro m X Y hx hy
  change Finset.univ.val.map (color X) = Finset.univ.val.map (color Y) → _
  intro h
  by_cases existsAnchor : ∃ a, X a ≠ ctr X
  · obtain ⟨a, ha⟩ := existsAnchor
    obtain ⟨σ, hs⟩ := pairUp (color X) (color Y) h
    obtain ⟨e, _, he⟩ := wl2_pointed m X Y a (σ a) hx hy ha (hs a)
    exact ⟨e, he⟩
  · push Not at existsAnchor
    refine ⟨Equiv.refl _, ?_⟩
    intro i j
    have eq := hx ((existsAnchor i).trans (existsAnchor j).symm)
    simp [eq]

module

public import Geom

@[expose] public section
noncomputable section
namespace WL

variable {ι : Type}

/-- Equal multisets of records admit a bijection of occurrences, including ties. -/
theorem pairUp [Fintype ι] {β : Type} (f g : ι → β)
    (h : Finset.univ.val.map f = Finset.univ.val.map g) :
    ∃ e : Equiv.Perm ι, ∀ i, f i = g (e i) := by
  classical
  have card (b : β) : Fintype.card {i // f i = b} = Fintype.card {i // g i = b} := by
    have hh := congrArg (Multiset.count b) h
    rw [Multiset.count_map, Multiset.count_map] at hh
    rw [Fintype.card_subtype, Fintype.card_subtype]
    simp only [eq_comm (a := b)] at hh
    exact hh
  let e (b : β) := Fintype.equivOfCardEq (card b)
  let p := (Equiv.sigmaFiberEquiv f).symm.trans
    ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv g))
  exact ⟨p, fun i => (e (f i) ⟨i, rfl⟩).property.symm⟩

def flipP (p : Pt) : Pt := (p.1, -p.2)
def topP (p : Pt) : Pt := (p.1, |p.2|)
def across (p q : Pt) := sq (topP p) (flipP (topP q))

@[simp] theorem flip_flip (p : Pt) : flipP (flipP p) = p := by simp [flipP]
theorem flip_inj : Function.Injective flipP := Function.LeftInverse.injective flip_flip
@[simp] theorem sq_flip (p q : Pt) : sq (flipP p) (flipP q) = sq p q := by
  simp only [flipP, sq]; ring

theorem across_comm (p q : Pt) : across p q = across q p := by
  simp only [across, topP, flipP, sq]; ring

theorem across_max (p q : Pt) (hp : p.2 ≠ 0) (hq : q.2 ≠ 0) :
    (sq p q = across p q ∧ sq p (flipP q) < across p q) ∨
    (sq p (flipP q) = across p q ∧ sq p q < across p q) := by
  simp only [across, sq, topP, flipP]
  rcases hp.lt_or_gt with p'|p' <;> rcases hq.lt_or_gt with q'|q'
  · right; rw [abs_of_neg p', abs_of_neg q']; constructor
    · ring
    · nlinarith [mul_pos_of_neg_of_neg p' q']
  · left; rw [abs_of_neg p', abs_of_pos q']; constructor
    · ring
    · nlinarith [mul_neg_of_neg_of_pos p' q']
  · left; rw [abs_of_pos p', abs_of_neg q']; constructor
    · ring
    · nlinarith [mul_neg_of_pos_of_neg p' q']
  · right; rw [abs_of_pos p', abs_of_pos q']; constructor
    · ring
    · nlinarith [mul_pos p' q']

def Within (X Y : ι → Pt) : Prop := ∀ i, Y i = X i ∨ Y i = flipP (X i)

theorem reflectWithin {X Y : ι → Pt} (h : Within X Y) :
    Within X (flipP ∘ Y) := by
  intro i
  rcases h i with u|u <;> simp [u]

theorem moved {X Y : ι → Pt} (h : Within X Y) {i : ι}
    (hi : X i ∉ Set.range Y) : Y i = flipP (X i) :=
  (h i).resolve_left (fun e => hi ⟨i, e⟩)

theorem off {X Y : ι → Pt} (h : Within X Y) {i : ι}
    (hi : X i ∉ Set.range Y) : (X i).2 ≠ 0 := by
  intro e
  apply hi
  exact ⟨i, (moved h hi).trans (Prod.ext rfl (show -(X i).2 = (X i).2 by rw [e, neg_zero]))⟩

theorem fold_unique {X Y : ι → Pt} (hx : Function.Injective X) (h : Within X Y)
    {i j : ι} (hi : X i ∉ Set.range Y) (hj : X j ∉ Set.range Y)
    (he : topP (X i) = topP (X j)) : i = j := by
  have h1 : (X i).1 = (X j).1 := (congrArg Prod.fst he : (topP (X i)).1 = (topP (X j)).1)
  have h2 : |(X i).2| = |(X j).2| := (congrArg Prod.snd he : (topP (X i)).2 = (topP (X j)).2)
  rcases abs_eq_abs.mp h2 with e|e
  · exact hx (Prod.ext h1 e)
  · exact False.elim (hi ⟨j, (moved h hj).trans (Prod.ext h1.symm e.symm)⟩)

variable [Fintype ι]

/-- Rematch every point common to the two sets to itself. -/
theorem rematch {X Y : ι → Pt} (hx : Function.Injective X) (hy : Function.Injective Y)
    (h : Within X Y) :
    ∃ e : Equiv.Perm ι, ∀ i, (X i ∈ Set.range Y → Y (e i) = X i) ∧
      (X i ∉ Set.range Y → Y (e i) = flipP (X i)) := by
  classical
  have ex (i : ι) : ∃ j, (X i ∈ Set.range Y → Y j = X i) ∧
      (X i ∉ Set.range Y → Y j = flipP (X i)) := by
    by_cases hi : X i ∈ Set.range Y
    · obtain ⟨j, e⟩ := hi
      exact ⟨j, fun _ => e, fun no => (no ⟨j,e⟩).elim⟩
    · exact ⟨i, fun yes => (hi yes).elim, fun _ => moved h hi⟩
  choose f hf using ex
  have diff (i j : ι) (hi : X i ∉ Set.range Y) (hj : X j ∈ Set.range Y)
      (eq : f i = f j) : False := by
    have e : Y i = X j := by
      rw [moved h hi, ← (hf i).2 hi, eq, (hf j).1 hj]
    rcases h j with u|u
    · have ij := hy (e.trans u.symm)
      exact hi (ij.symm ▸ hj)
    · apply hi
      exact ⟨j, by rw [u, ← e, moved h hi, flip_flip]⟩
  have inj : Function.Injective f := by
    intro i j e
    have ye := congrArg Y e
    by_cases hi : X i ∈ Set.range Y <;> by_cases hj : X j ∈ Set.range Y
    · exact hx (by rwa [← (hf i).1 hi, ← (hf j).1 hj])
    · exact (diff j i hj hi e.symm).elim
    · exact (diff i j hi hj e).elim
    · exact hx (flip_inj (by rwa [← (hf i).2 hi, ← (hf j).2 hj]))
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨inj, rfl⟩), hf⟩

def Rows (X Y : ι → Pt) : Prop :=
  ∀ i, ∀ f : ℝ → ℝ, ∑ j, f (sq (X i) (X j)) = ∑ j, f (sq (Y i) (Y j))

theorem reflectRows {X Y : ι → Pt} (h : Rows X Y) : Rows X (flipP ∘ Y) := by
  intro i f
  simpa only [Function.comp_apply, sq_flip] using h i f

/-- One extremal neighbor would change the occurrence count at its longer length. -/
theorem no_leaf {X Y : ι → Pt} (hx : Function.Injective X) (hy : Function.Injective Y)
    (h : Within X Y) (rows : Rows X Y) {i j : ι}
    (fixed : Y i = X i) (hi : (X i).2 ≠ 0) (hj : X j ∉ Set.range Y)
    (strict : ∀ k, X k ∉ Set.range Y → k ≠ j →
      across (X i) (X k) < across (X i) (X j)) : False := by
  classical
  obtain ⟨e, he⟩ := rematch hx hy h
  let M := across (X i) (X j)
  let f : ℝ → ℝ := fun z => if z = M then 1 else 0
  let D := fun k => f (sq (X i) (X k)) - f (sq (X i) (Y (e k)))
  have zero : ∑ k, D k = 0 := by
    have hh := rows i f
    rw [fixed] at hh
    unfold D
    rw [Finset.sum_sub_distrib, hh, Equiv.sum_comp e (fun k => f (sq (X i) (Y k))), sub_self]
  have oth : ∀ k ∈ Finset.univ, k ≠ j → D k = 0 := by
    intro k _ hkj
    unfold D
    by_cases hk : X k ∈ Set.range Y
    · rw [(he k).1 hk, sub_self]
    rw [(he k).2 hk]
    have lt : across (X i) (X k) < M := strict k hk hkj
    have both : sq (X i) (X k) < M ∧ sq (X i) (flipP (X k)) < M := by
      rcases across_max (X i) (X k) hi (off h hk) with ⟨e1, l⟩|⟨e1, l⟩
      · exact ⟨e1.trans_lt lt, l.trans lt⟩
      · exact ⟨l.trans lt, e1.trans_lt lt⟩
    simp [f, both.1.ne, both.2.ne]
  rw [Finset.sum_eq_single j oth (by simp)] at zero
  unfold D at zero
  rw [(he j).2 hj] at zero
  rcases across_max (X i) (X j) hi (off h hj) with ⟨e1,l⟩|⟨e1,l⟩
  · simp [f, M, e1, l.ne] at zero
  · simp [f, M, e1, l.ne] at zero

/-- Both classes of unmatched singletons cannot be nonempty. -/
theorem alignment {X Y : ι → Pt} (hx : Function.Injective X) (hy : Function.Injective Y)
    (h : Within X Y) (hr : Rows X Y) :
    ∃ e : Equiv.Perm ι, (∀ i, Y (e i) = X i) ∨ (∀ i, Y (e i) = flipP (X i)) := by
  classical
  let Z := flipP ∘ Y
  have hz : Function.Injective Z := flip_inj.comp hy
  have hw : Within X Z := reflectWithin h
  by_cases right : ∀ i, X i ∈ Set.range Y
  · obtain ⟨e, he⟩ := rematch hx hy h
    exact ⟨e, .inl fun i => (he i).1 (right i)⟩
  by_cases left : ∀ i, X i ∈ Set.range Z
  · obtain ⟨e, he⟩ := rematch hx hz hw
    exact ⟨e, .inr fun i => flip_inj (by rw [flip_flip]; exact (he i).1 (left i))⟩
  push Not at left right
  let A := Finset.univ.filter (fun i => X i ∉ Set.range Z)
  let B := Finset.univ.filter (fun i => X i ∉ Set.range Y)
  let U := fun i => topP (X i)
  let V := fun i => flipP (U i)
  have am (i) : i ∈ A ↔ X i ∉ Set.range Z := by simp [A]
  have bm (i) : i ∈ B ↔ X i ∉ Set.range Y := by simp [B]
  obtain ⟨i₀, hi₀⟩ := left
  obtain ⟨j₀, hj₀⟩ := right
  have up : ∀ p ∈ A.image U, 0 < p.2 := by
    intro p hp
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hp
    exact abs_pos.mpr (off hw ((am i).mp hi))
  have dn : ∀ p ∈ B.image V, p.2 < 0 := by
    intro p hp
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hp
    exact neg_neg_of_pos (abs_pos.mpr (off h ((bm j).mp hj)))
  obtain ⟨p, hp, q, hq, bound, one⟩ := leaf (A.image U) (B.image V)
    (Finset.Nonempty.image ⟨i₀, (am _).mpr hi₀⟩ _)
    (Finset.Nonempty.image ⟨j₀, (bm _).mpr hj₀⟩ _) up dn
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hq
  have ni := (am i).mp hi
  have nj := (bm j).mp hj
  exfalso
  rcases one with one|one
  · have fix : Y i = X i := flip_inj (moved hw ni)
    apply no_leaf hx hy h hr fix (off hw ni) nj
    intro k hk hkj
    have mem := Finset.mem_image_of_mem V ((bm _).mpr hk)
    apply lt_of_le_of_ne (bound _ (Finset.mem_image_of_mem U hi) _ mem)
    intro eq
    exact hkj (fold_unique hx h hk nj (flip_inj (one _ mem eq)))
  · have fix : Z j = X j := by simp [Z, moved h nj]
    apply no_leaf hx hz hw (reflectRows hr) fix (off h nj) ni
    intro k hk hki
    rw [across_comm (X j) (X k), across_comm (X j) (X i)]
    have mem := Finset.mem_image_of_mem U ((am _).mpr hk)
    apply lt_of_le_of_ne (bound _ mem _ (Finset.mem_image_of_mem V hj))
    intro eq
    exact hki (fold_unique hx hw hk ni (one _ mem eq))

end WL

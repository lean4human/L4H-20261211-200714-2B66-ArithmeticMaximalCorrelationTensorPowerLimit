import Target

-- Represent the restriction of a trace functional by a matrix in the subspace.

namespace AMC
open Matrix Finset
open scoped ComplexOrder
noncomputable section

abbrev M (a : Type) := Matrix a a ℂ
variable {a : Type} [Fintype a] [DecidableEq a]

def pairing (F : Submodule ℂ (M a)) (D : M a) : Module.Dual ℂ F where
  toFun X := (D * X.val).trace
  map_add' X Y := by simp [mul_add]
  map_smul' r X := by simp

omit [DecidableEq a] in
theorem trace_separates {F : Submodule ℂ (M a)} (hs : ∀ X ∈ F, Xᴴ ∈ F)
    (D : M a) (hd : D ∈ F) (h : ∀ X ∈ F, (D * X).trace = 0) : D = 0 :=
  trace_mul_conjTranspose_self_eq_zero_iff.mp (h Dᴴ (hs D hd))

theorem project_trace (F : Submodule ℂ (M a)) (hs : ∀ X ∈ F, Xᴴ ∈ F) (S : M a) :
    ∃ D ∈ F, ∀ X ∈ F, (D * X).trace = (S * X).trace := by
  let P : F →ₗ[ℂ] Module.Dual ℂ F :=
    { toFun := fun D => pairing F D.val
      map_add' := by
        intro x y
        apply LinearMap.ext
        intro z
        simp [pairing,add_mul]
      map_smul' := by
        intro r x
        apply LinearMap.ext
        intro z
        simp [pairing] }
  have hi : Function.Injective P := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro x hx
    apply Subtype.ext
    apply trace_separates hs x.val x.property
    intro Y hY
    exact DFunLike.congr_fun hx ⟨Y,hY⟩
  have he : Module.finrank ℂ F = Module.finrank ℂ (Module.Dual ℂ F) := by
    simp [Module.Dual]
  have hu := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mp hi
  obtain ⟨x,hx⟩ := hu (pairing F S)
  exact ⟨x.val,x.property,fun Y hY => DFunLike.congr_fun hx ⟨Y,hY⟩⟩

theorem project_hermitian {F : Submodule ℂ (M a)} (hs : ∀ X ∈ F, Xᴴ ∈ F)
    {S D : M a} (hS : Sᴴ = S) (hd : D ∈ F)
    (ht : ∀ X ∈ F, (D * X).trace = (S * X).trace) : Dᴴ = D := by
  apply sub_eq_zero.mp
  apply trace_separates hs _ (F.sub_mem (hs D hd) hd)
  intro X hx
  have e := congrArg star (ht Xᴴ (hs X hx))
  simp only [← trace_conjTranspose,conjTranspose_mul,conjTranspose_conjTranspose,hS] at e
  rw [sub_mul,trace_sub,ht X hx,trace_mul_comm, e,trace_mul_comm,sub_self]

theorem projected_intertwine {F : Submodule ℂ (M a)} (hs : ∀ X ∈ F, Xᴴ ∈ F)
    (hm : ∀ X ∈ F, ∀ Y ∈ F, X * Y ∈ F) {S D : M a} (hd : D ∈ F)
    (ht : ∀ X ∈ F, (D * X).trace = (S * X).trace)
    {X Y : M a} (hx : X ∈ F) (hy : Y ∈ F) (he : S * X = Y * S) :
    D * X = Y * D := by
  apply sub_eq_zero.mp
  apply trace_separates hs _ (F.sub_mem (hm D hd X hx) (hm Y hy D hd))
  intro Z hz
  rw [sub_mul,trace_sub, Matrix.mul_assoc D,ht _ (hm X hx Z hz),
    ← Matrix.mul_assoc S, he,Matrix.mul_assoc Y,trace_mul_comm Y,Matrix.mul_assoc,
    Matrix.mul_assoc Y,trace_mul_comm Y,Matrix.mul_assoc,ht _ (hm Z hz Y hy),sub_self]

end
end AMC

-- Projection of the marginal square root onto the algebra preserves its intertwining relations.

namespace AMC
open Matrix Finset
open scoped ComplexOrder
noncomputable section

variable {a : Type} [Fintype a] [DecidableEq a]
def ScalarOn (E X : M a) := ∃ c : ℂ, X = c • E

theorem nonscalar_hermitian {F : Submodule ℂ (M a)} (hs : ∀ X ∈ F, Xᴴ ∈ F)
    {E S : M a} (hS : Sᴴ = S) {X : M a} (hx : X ∈ F) (h : ¬ScalarOn E X)
    (hc : S * X = X * S) :
    ∃ D ∈ F, Dᴴ = D ∧ S * D = D * S ∧ ¬ScalarOn E D := by
  have he := congrArg Matrix.conjTranspose hc
  rw [conjTranspose_mul,conjTranspose_mul,hS] at he
  by_cases ha : ScalarOn E (X + Xᴴ)
  · refine ⟨Complex.I • (X - Xᴴ),F.smul_mem _ (F.sub_mem hx (hs X hx)),?_,?_,?_⟩
    · simp [conjTranspose_smul, neg_smul, ← smul_neg]
    · rw [Matrix.mul_smul,Matrix.smul_mul,mul_sub,sub_mul,hc,he]
    rintro ⟨b,hb⟩
    obtain ⟨c,hc'⟩ := ha
    apply h
    refine ⟨(c - Complex.I*b)/2,?_⟩
    have hx' : X - Xᴴ = (-Complex.I*b) • E := by
      rw [mul_smul,← hb,smul_smul,neg_mul,Complex.I_mul_I,neg_neg,one_smul]
    calc
      X = (2⁻¹ : ℂ) • ((X + Xᴴ) + (X - Xᴴ)) := by module
      _ = _ := by rw [hx',hc',← add_smul,smul_smul]; congr 1; ring
  exact ⟨X + Xᴴ,F.add_mem hx (hs X hx),by simp [add_comm],by rw [mul_add,add_mul,hc,he],ha⟩

theorem nonscalar_commuting (F : Submodule ℂ (M a)) (hs : ∀ X ∈ F, Xᴴ ∈ F)
    (hm : ∀ X ∈ F, ∀ Y ∈ F, X * Y ∈ F) (E S : M a)
    (hu : ∀ X ∈ F, E * X = X ∧ X * E = X) (hS : Sᴴ = S)
    (faithful : ∀ X ∈ F, (S * (Xᴴ * X)).trace = 0 → X = 0)
    (modular : ∀ X ∈ F, ∃ Y ∈ F, S * X = Y * S)
    (nt : ∃ X ∈ F, ¬ScalarOn E X) :
    ∃ D ∈ F, Dᴴ = D ∧ S * D = D * S ∧ ¬ScalarOn E D := by
  obtain ⟨D,hd,ht⟩ := project_trace F hs S
  have hh := project_hermitian hs hS hd ht
  have cancel (Z) (hz : Z ∈ F) (he : Z * D = 0) : Z = 0 := by
    apply faithful Z hz
    rw [← ht _ (hm _ (hs Z hz) Z hz), ← Matrix.mul_assoc,
      trace_mul_cycle,he,zero_mul,trace_zero]
  have comm (X) (hx : X ∈ F) (h : D * X = X * D) : S * X = X * S := by
    obtain ⟨Y,hy,he⟩ := modular X hx
    have h' := projected_intertwine hs hm hd ht hx hy he
    have e : X - Y = 0 := cancel _ (F.sub_mem hx hy) (by rw [sub_mul,← h,h',sub_self])
    rwa [← sub_eq_zero.mp e] at he
  by_cases h : ScalarOn E D
  · obtain ⟨c,rfl⟩ := h
    obtain ⟨X,hx,hn⟩ := nt
    apply nonscalar_hermitian hs hS hx hn
    apply comm X hx
    rw [Matrix.smul_mul,Matrix.mul_smul,(hu X hx).1,(hu X hx).2]
  exact ⟨D,hd,hh,comm D hd rfl,h⟩

end
end AMC

-- Equality in the variance inequality gives one identity for every Kraus operator.

namespace AMC
open Matrix Finset
open scoped ComplexOrder
noncomputable section

variable {a b j : Type} [Fintype a] [Fintype b] [Fintype j]
abbrev Rect (a b : Type) := Matrix a b ℂ

def pushM (H : j → Rect a b) (X : M b) := ∑ i, H i * X * (H i)ᴴ

omit [Fintype a] in
theorem push_star (H : j → Rect a b) (X : M b) :
    (pushM H X)ᴴ = pushM H Xᴴ := by
  simp [pushM,conjTranspose_sum,Matrix.mul_assoc]

omit [Fintype a] in
theorem push_add (H : j → Rect a b) (X Y : M b) :
    pushM H (X + Y) = pushM H X + pushM H Y := by
  simp [pushM,Matrix.mul_add,Matrix.add_mul,sum_add_distrib]

omit [Fintype a] in
theorem push_smul (H : j → Rect a b) (r : ℂ) (X : M b) :
    pushM H (r • X) = r • pushM H X := by
  simp [pushM,Finset.smul_sum]

def E (S : M a) (X : Rect a b) : ℝ := ((S * S) * (X * Xᴴ)).trace.re

theorem energy (S : M a) (X : Rect a b) (hs : Sᴴ = S) :
    E S X = ((S*X) * (S*X)ᴴ).trace.re := by
  unfold E
  rw [conjTranspose_mul,hs,← Matrix.mul_assoc _ Xᴴ S,trace_mul_comm _ S,← Matrix.mul_assoc S,← Matrix.mul_assoc S,Matrix.mul_assoc (S*S)]

theorem energy_nn {S : M a} (hs : Sᴴ = S) (X : Rect a b) : 0 ≤ E S X := by
  rw [energy S X hs]
  exact (Complex.nonneg_iff.mp (posSemidef_self_mul_conjTranspose (S*X)).trace_nonneg).1

theorem energy_zero {S : M a} (hs : Sᴴ = S) {X : Rect a b} (h : E S X = 0) : S * X = 0 := by
  rw [energy S X hs] at h
  have he := (Complex.nonneg_iff.mp (posSemidef_self_mul_conjTranspose (S*X)).trace_nonneg).2
  exact trace_mul_conjTranspose_self_eq_zero_iff.mp (Complex.ext h he.symm)

theorem energy_smul (S : M a) (X : Rect a b) (c : ℝ) :
    E S ((c : ℂ) • X) = c^2 * E S X := by
  simp [E,conjTranspose_smul,pow_two,mul_assoc]

structure Channel (S : M a) (T : M b) (H : j → Rect a b) (P : M a) : Prop where
  hs : Sᴴ = S
  unit : ∑ i, H i * (H i)ᴴ = P
  left : ∀ i, P * H i = H i
  right : Pᴴ = P
  preserve : ∀ X, ((S*S) * pushM H X).trace = ((T*T) * X).trace
  faithful : ∀ X, P * X = X → S * X = 0 → X = 0

variable {S P : M a} {T : M b} {H : j → Rect a b}

theorem Channel.support (h : Channel S T H P) (X : M b) : P * pushM H X = pushM H X := by
  simp [pushM,Finset.mul_sum,← Matrix.mul_assoc,h.left]

theorem Channel.supportR (h : Channel S T H P) (X : M b) : pushM H X * P = pushM H X := by
  have e := congrArg Matrix.conjTranspose (h.support Xᴴ)
  simpa only [conjTranspose_mul,push_star,conjTranspose_conjTranspose,h.right] using e

theorem Channel.variance (h : Channel S T H P) (X : M b) :
    ∑ i, (H i * X - pushM H X * H i) * (H i * X - pushM H X * H i)ᴴ =
      pushM H (X * Xᴴ) - pushM H X * (pushM H X)ᴴ := by
  let Y := pushM H X
  have e (i : j) :
      (H i * X - Y * H i) * (H i * X - Y * H i)ᴴ =
        H i * (X * Xᴴ) * (H i)ᴴ - H i * X * (H i)ᴴ * Yᴴ -
        (Y * (H i * Xᴴ * (H i)ᴴ) - Y * (H i * (H i)ᴴ) * Yᴴ) := by
    simp only [conjTranspose_sub,conjTranspose_mul,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_assoc]
    abel
  unfold Y at e
  simp_rw [e,sum_sub_distrib,← Matrix.sum_mul,← Matrix.mul_sum]
  rw [h.unit]
  change pushM H (X * Xᴴ) - pushM H X * Yᴴ -
    (Y * pushM H Xᴴ - Y * P * Yᴴ) = _
  rw [← push_star,show Y * P = Y from h.supportR X,sub_self,sub_zero]

theorem Channel.energy_diff (h : Channel S T H P) (X : M b) :
    E T X - E S (pushM H X) = ∑ i, E S (H i * X - pushM H X * H i) := by
  unfold E
  rw [← h.preserve,← Complex.sub_re,← trace_sub,← mul_sub,← h.variance]
  simp [Finset.mul_sum,trace_sum,Complex.re_sum]

theorem Channel.bound (h : Channel S T H P) (X : M b) :
    E S (pushM H X) ≤ E T X := by
  rw [← sub_nonneg,h.energy_diff]
  exact sum_nonneg fun i _ => energy_nn h.hs _

theorem Channel.rigid (h : Channel S T H P) (X : M b)
    (he : E S (pushM H X) = E T X) (i : j) : H i * X = pushM H X * H i := by
  have e := h.energy_diff X
  rw [he,sub_self] at e
  have hz := (sum_eq_zero_iff_of_nonneg (fun k _ => energy_nn h.hs
    (H k * X - pushM H X * H k))).mp e.symm i (mem_univ i)
  apply sub_eq_zero.mp
  have hk : P * (H i * X - pushM H X * H i) = H i * X - pushM H X * H i := by
    rw [Matrix.mul_sub,← Matrix.mul_assoc,h.left,← Matrix.mul_assoc,h.support]
  have hm := h.faithful _ (show P * ((H i * X - pushM H X * H i) *
      (H i * X - pushM H X * H i)ᴴ) = _ by rw [← Matrix.mul_assoc,hk])
    (by rw [← Matrix.mul_assoc,energy_zero h.hs hz,Matrix.zero_mul])
  exact trace_mul_conjTranspose_self_eq_zero_iff.mp (by rw [hm,trace_zero])

end
end AMC

-- The two families are adjoint after weighting by the marginal square roots.

namespace AMC
open Matrix Finset
open scoped ComplexOrder
noncomputable section
variable {a b j : Type} [Fintype a] [Fintype b] [Fintype j]
variable {S P L : M a} {T Q N : M b} {H : j → Rect a b} {G : j → Rect b a}

def fixedSpace (H : j → Rect a b) (G : j → Rect b a) : Submodule ℂ (M a) where
  carrier := {X | pushM H (pushM G X) = X}
  zero_mem' := by simp [pushM]
  add_mem' := by
    intro x y hx hy
    change pushM H (pushM G x) = x at hx
    change pushM H (pushM G y) = y at hy
    simp [push_add,hx,hy]
  smul_mem' := by
    intro r x hx
    change pushM H (pushM G x) = x at hx
    simp [push_smul,hx]

theorem fixed_star (X : M a) (hx : X ∈ fixedSpace H G) : Xᴴ ∈ fixedSpace H G := by
  change pushM H (pushM G X) = X at hx
  change pushM H (pushM G Xᴴ) = Xᴴ
  rw [← push_star,← push_star,hx]

theorem transfer (h : Channel S T H P) (g : Channel T S G Q)
    {X : M a} {Y : M b} (hx : pushM H Y = X) (hy : pushM G X = Y) (i : j) :
    H i * Y = X * H i := by
  have he := h.bound Y
  have hf := g.bound X
  rw [hx] at he
  rw [hy] at hf
  have e := h.rigid Y (by rw [hx]; exact le_antisymm he hf) i
  rwa [hx] at e

theorem push_mul {X : M a} {Y : M b} (h : ∀ i, H i * Y = X * H i) (D : M b) :
    pushM H (Y * D) = X * pushM H D := by
  unfold pushM
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  rw [← Matrix.mul_assoc,h]
  simp only [Matrix.mul_assoc]

theorem fixed_mul (h : Channel S T H P) (g : Channel T S G Q)
    (X : M a) (hx : X ∈ fixedSpace H G) (Z : M a) (hz : Z ∈ fixedSpace H G) :
    X * Z ∈ fixedSpace H G := by
  change pushM H (pushM G X) = X at hx
  change pushM H (pushM G Z) = Z at hz
  change pushM H (pushM G (X * Z)) = X * Z
  rw [push_mul (transfer g h rfl hx),push_mul (transfer h g hx rfl),hz]

structure Bridge (S L : M a) (T N : M b) (H : j → Rect a b) (G : j → Rect b a)
    (P : M a) (Q : M b) : Prop where
  h : Channel S T H P
  g : Channel T S G Q
  si : L * S = P
  ti : N * T = Q
  sh : S * L = P
  th : T * N = Q
  lp : P * L = L
  nq : Q * N = N
  ps : P * S = S
  qt : Q * T = T
  lh : Lᴴ = L
  nh : Nᴴ = N
  bridge : ∀ i, S * H i = (G i)ᴴ * T

theorem Bridge.flip (d : Bridge S L T N H G P Q) : Bridge T N S L G H Q P :=
  ⟨d.g,d.h,d.ti,d.si,d.th,d.sh,d.nq,d.lp,d.qt,d.ps,d.nh,d.lh,fun i => by
    have he := congrArg Matrix.conjTranspose (d.bridge i)
    rw [conjTranspose_mul,conjTranspose_mul,d.h.hs,d.g.hs,conjTranspose_conjTranspose] at he
    exact he.symm⟩

theorem Bridge.twist (d : Bridge S L T N H G P Q)
    {X : M a} {Y : M b} (hx : pushM H Y = X) (hy : pushM G X = Y) :
    pushM G (S * X * L) = T * Y * N := by
  have e (i : j) : (G i)ᴴ = S * H i * N := by
    rw [d.bridge,Matrix.mul_assoc,d.th]
    have ht := congrArg Matrix.conjTranspose (d.g.left i)
    rw [conjTranspose_mul,d.g.right] at ht
    exact ht.symm
  have he (i : j) : S * X * L * (G i)ᴴ = (G i)ᴴ * (T * Y * N) := by
    conv_lhs => rw [e,Matrix.mul_assoc,← Matrix.mul_assoc L,← Matrix.mul_assoc L,d.si,d.h.left,
      ← Matrix.mul_assoc,Matrix.mul_assoc S,← transfer d.h d.g hx hy,← Matrix.mul_assoc,d.bridge]
    simp only [Matrix.mul_assoc]
  have ht : pushM G (S * X * L) = Q * (T * Y * N) := by
    unfold pushM
    rw [← d.g.unit,Finset.sum_mul]
    exact sum_congr rfl fun i _ => by rw [Matrix.mul_assoc,he]; simp only [Matrix.mul_assoc]
  rw [ht,← Matrix.mul_assoc,← Matrix.mul_assoc,d.qt]

theorem Bridge.modular (d : Bridge S L T N H G P Q) (X : M a)
    (hx : X ∈ fixedSpace H G) : S*X*L ∈ fixedSpace H G := by
  change pushM H (pushM G X) = X at hx
  change pushM H (pushM G (S*X*L)) = S*X*L
  rw [d.twist hx rfl,d.flip.twist rfl hx]

end
end AMC

-- A nonscalar fixed element gives Hermitian observables with identical action on the state.

namespace AMC
open Matrix Finset
open scoped ComplexOrder
noncomputable section
variable {a b j : Type} [Fintype a] [Fintype b] [Fintype j]
variable {S P L : M a} {T Q N : M b} {H : j → Rect a b} {G : j → Rect b a}

theorem Bridge.support (d : Bridge S L T N H G P Q) (X : M a) (hx : X ∈ fixedSpace H G) :
    P * X = X ∧ X * P = X := by
  change pushM H (pushM G X) = X at hx
  exact hx ▸ And.intro (d.h.support (pushM G X)) (d.h.supportR (pushM G X))

theorem Bridge.perfect [DecidableEq a] (d : Bridge S L T N H G P Q)
    (W : M a) (hw : Wᴴ = W) (hw' : W*W = S)
    (nt : ∃ X ∈ fixedSpace H G, ¬ScalarOn P X) :
    ∃ (X : M a) (Y : M b), Xᴴ = X ∧ Yᴴ = Y ∧ ¬ScalarOn P X ∧ P * X = X ∧ X * P = X ∧
      S * X = X * S ∧ ∀ i, X * (S * H i) = S * H i * Y := by
  have hf (X) (hx : X ∈ fixedSpace H G) (hz : (S * (Xᴴ * X)).trace = 0) : X = 0 := by
    have he : X * W = 0 := by
      apply trace_conjTranspose_mul_self_eq_zero_iff.mp
      rw [conjTranspose_mul,hw,← Matrix.mul_assoc,trace_mul_cycle,← Matrix.mul_assoc,
        hw',Matrix.mul_assoc S]
      exact hz
    have hx' : X * S = 0 := by rw [← hw',← Matrix.mul_assoc,he,zero_mul]
    rw [← (d.support X hx).2,← d.sh,← Matrix.mul_assoc,hx',zero_mul]
  have hm (X) (hx : X ∈ fixedSpace H G) :
      ∃ Y ∈ fixedSpace H G, S * X = Y * S := by
    refine ⟨_,d.modular X hx,?_⟩
    rw [Matrix.mul_assoc _ L,d.si,Matrix.mul_assoc,(d.support X hx).2]
  obtain ⟨X,hx,hh,hc,hn⟩ := nonscalar_commuting (fixedSpace H G) fixed_star
    (fixed_mul d.h d.g) P S d.support d.h.hs hf hm nt
  obtain ⟨hl,hr⟩ := d.support X hx
  refine ⟨X,pushM G X,hh,by rw [push_star,hh],hn,hl,hr,hc,?_⟩
  intro i
  change pushM H (pushM G X) = X at hx
  rw [← Matrix.mul_assoc,← hc, Matrix.mul_assoc, ← transfer d.h d.g hx rfl,
    ← Matrix.mul_assoc]

end
end AMC

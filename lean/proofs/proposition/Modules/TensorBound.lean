import ArithmeticGap

-- Keep joint states indexed by a pair of strings, as in the target.

namespace AMC
open Matrix Finset
open scoped ComplexOrder
noncomputable section
variable {a b j : Type} [Fintype a] [Fintype b] [Fintype j]
variable {C : j → Rect a b}

abbrev Fp (n : ℕ) (a : Type) := Fin n → a
def pn (n : ℕ) (X : Rect a b) : Rect (Fp n a) (Fp n b) :=
  Matrix.of fun i k => ∏ s, X (i s) (k s)
def copies (n : ℕ) (C : j → Rect a b) (i : Fp n j) : Rect (Fp n a) (Fp n b) :=
  Matrix.of fun x y => ∏ s, C (i s) (x s) (y s)
def groupedPower (n : ℕ) (ρ : M (a × b)) : M (Fp n a × Fp n b) :=
  Matrix.of fun x y => ∏ s, ρ (x.1 s,x.2 s) (y.1 s,y.2 s)

variable (n : ℕ)
omit [Fintype a] [Fintype j] in
theorem pn_mul (X : Rect a b) (Y : Rect b j) : pn n (X*Y) = pn n X * pn n Y := by
  ext i k : 1
  simp only [pn,Matrix.of_apply,Matrix.mul_apply,← prod_mul_distrib]
  exact Fintype.prod_sum (fun s t => X (i s) t * Y t (k s))

omit [Fintype a] [Fintype b] in
theorem pn_adj (X : Rect a b) : pn n Xᴴ = (pn n X)ᴴ := by
  ext i k : 1
  simp [pn,star_prod]

omit [Fintype a] in
theorem pn_one [DecidableEq a] : pn n (1 : M a) = 1 := by
  ext i k : 1
  rw [Matrix.one_apply]
  by_cases h : i = k
  · simp [pn,h]
  obtain ⟨s,hs⟩ := Function.ne_iff.mp h
  rw [ite_eq_right h]
  exact prod_eq_zero (mem_univ s) (by simp [hs])

omit [Fintype a] [Fintype b] in
theorem copies_bi (C : j → Rect a b) :
    groupedPower n (bi C) = bi (copies n C) := by
  ext x y : 1
  simp only [groupedPower,bi,copies,Matrix.of_apply,star_prod,← prod_mul_distrib]
  exact Fintype.prod_sum (fun s i => C i (x.1 s) (x.2 s) * star (C i (y.1 s) (y.2 s)))

omit [Fintype a] [Fintype b] [Fintype j] in
theorem copies_dag (C : j → Rect a b) : dag (copies n C) = copies n (dag C) := by
  funext i
  ext x y : 1
  simp [copies,dag,star_prod]

theorem copies_gram (C : j → Rect a b) : gram (copies n C) = pn n (gram C) := by
  rw [← bi_left,← copies_bi,← bi_left]
  ext x y : 1
  simp only [leftM,groupedPower,pn,Matrix.of_apply]
  exact (Fintype.prod_sum (fun s i => bi C (x s,i) (y s,i))).symm

omit [Fintype b] [Fintype j] in
theorem copies_left (U : M a) (C : j → Rect a b) (i : Fp n j) :
    copies n (fun k => U * C k) i = pn n U * copies n C i := by
  ext x y : 1
  simp only [pn,copies,Matrix.of_apply,Matrix.mul_apply,← prod_mul_distrib]
  exact Fintype.prod_sum (fun s k => U (x s) k * C (i s) k (y s))

theorem copies_scaled (U : M a) (V : M b) (C : j → Rect a b) :
    copies n (scaled U V C) = scaled (pn n U) (pn n V) (copies n C) := by
  funext i
  unfold scaled
  rw [← copies_left]
  ext x y : 1
  simp only [pn,copies,Matrix.of_apply,Matrix.mul_apply,← prod_mul_distrib]
  exact Fintype.prod_sum (fun s k => (U * C (i s)) (x s) k * V k (y s))

def rootPower {A : M a} (r : Root A) : Root (pn n A) :=
  ⟨pn n r.W,pn n r.U,pn n r.P,by rw [← pn_adj,r.w],by rw [← pn_adj,r.u],
    by rw [← pn_adj,r.p],by rw [← pn_mul,← pn_mul,r.eq],
    by rw [← pn_mul,r.wu],by rw [← pn_mul,r.uw],by rw [← pn_mul,r.pw],
    by rw [← pn_mul,r.pu]⟩

end
end AMC

-- Vectorization identifies a Kraus map with a matrix on pairs of indices.

namespace AMC
open Matrix Finset
open scoped ComplexOrder
noncomputable section
variable {a b j : Type} [Fintype a] [Fintype b] [Fintype j]

def vec (X : M a) : a × a → ℂ := fun p => X p.1 p.2
def asM (x : a × a → ℂ) : M a := Matrix.of fun i k => x (i,k)
def matK (C : j → Rect a b) : Rect (a × a) (b × b) := Matrix.of fun x y =>
  ∑ i, C i x.1 y.1 * star (C i x.2 y.2)

omit [Fintype a] [Fintype b] in
theorem matK_adj (C : j → Rect a b) : (matK C)ᴴ = matK (dag C) := by
  ext i k : 1
  simp [matK,dag,star_sum,mul_comm]

omit [Fintype a] in
theorem vec_push (C : j → Rect a b) (Y : M b) :
    matK C *ᵥ vec Y = vec (pushM C Y) := by
  funext x
  simp only [matK,vec,mulVec,dotProduct,Matrix.of_apply, pushM,Matrix.sum_apply,
    Matrix.mul_apply,conjTranspose_apply,sum_mul,Fintype.sum_prod_type]
  conv_rhs => rw [sum_comm]
  conv_lhs => rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro l _
  ring

def vn {n : ℕ} (X : M (Fp n a)) : Fp n (a × a) → ℂ :=
  fun x => X (fun s => (x s).1) (fun s => (x s).2)

theorem vn_dot {n : ℕ} (X Y : M (Fp n a)) :
    star (vn X) ⬝ᵥ vn Y = (Xᴴ * Y).trace := by
  let e := Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => a) (fun _ => a)
  trans ∑ p : (Fp n a × Fp n a), star (X p.1 p.2) * Y p.1 p.2
  · exact e.sum_comp (fun p => star (X p.1 p.2) * Y p.1 p.2)
  simp only [Fintype.sum_prod_type,trace,diag_apply,Matrix.mul_apply,conjTranspose_apply]
  rw [sum_comm]

theorem vn_push (n : ℕ) (C : j → Rect a b) (Y : M (Fp n b)) :
    pn n (matK C) *ᵥ vn Y = vn (pushM (copies n C) Y) := by
  let e := Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => b) (fun _ => b)
  funext x
  let z := ((fun s => (x s).1),(fun s => (x s).2))
  have he (y : Fp n (b × b)) :
      pn n (matK C) x y = matK (copies n C) z (e y) := by
    simp only [pn,matK,Matrix.of_apply,copies,star_prod,← prod_mul_distrib]
    exact Fintype.prod_sum (fun s i => C i (x s).1 (y s).1 * star (C i (x s).2 (y s).2))
  change (pn n (matK C) *ᵥ vn Y) x = vec (pushM (copies n C) Y) z
  rw [← vec_push]
  simp only [mulVec,dotProduct,he]
  exact e.sum_comp (fun p => matK (copies n C) z p * vec Y p)

end
end AMC

-- A product of eigenvalues either has a subunit factor or consists entirely of ones.

namespace AMC
open Matrix Finset
open scoped ComplexOrder
noncomputable section
variable {a b j : Type} [Fintype a] [Fintype b] [Fintype j]

def mass (x : a → ℂ) := (star x ⬝ᵥ x).re

theorem mass_eq (x : a → ℂ) : mass x = ∑ i, ‖x i‖^2 := by
  have h : star x ⬝ᵥ x = ((∑ i, ‖x i‖^2 : ℝ) : ℂ) := by
    simp [dotProduct,Complex.ofReal_sum,Complex.sq_norm,Complex.normSq_eq_conj_mul_self]
  rw [mass,h,Complex.ofReal_re]

theorem mass_nn (x : a → ℂ) : 0 ≤ mass x := by
  rw [mass_eq]
  exact sum_nonneg fun _ _ => sq_nonneg _

theorem vec_CS (x y : a → ℂ) : ‖star x ⬝ᵥ y‖^2 ≤ mass x * mass y := by
  rw [mass_eq,mass_eq]
  refine le_trans ?_ (sum_mul_sq_le_sq_mul_sq univ (fun i => ‖x i‖) (fun i => ‖y i‖))
  apply pow_le_pow_left₀ (norm_nonneg _)
  unfold dotProduct
  exact (norm_sum_le _ _).trans (by simp)

omit [Fintype a] in
theorem pn_diag [DecidableEq a] (n : ℕ) (f : a → ℝ) :
    pn n (diagonal fun i => (f i : ℂ)) =
      diagonal (fun x : Fp n a => ((∏ i, f (x i) : ℝ) : ℂ)) := by
  ext x y : 1
  rw [diagonal_apply]
  by_cases h : x = y
  · simp [pn,h,Complex.ofReal_prod]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  rw [ite_eq_right h]
  exact prod_eq_zero (mem_univ i) (by simp [hi])

theorem gap_exists (f : a → ℝ) (lo : ∀ i, 0 ≤ f i) (hi : ∀ i, f i ≤ 1) :
    ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ ∀ (n : ℕ) (x : Fp n a),
      (∏ s, f (x s)) ≤ q ∨ ∀ s, f (x s) = 1 := by
  let h := insert (0 : ℝ) ((univ.filter fun i => f i < 1).image f)
  have hn : 0 ∈ h := mem_insert_self _ _
  let q := h.max' ⟨0,hn⟩
  refine ⟨q,le_max' h 0 hn,?_,?_⟩
  · have he : q ∈ h := max'_mem h _
    rcases mem_insert.mp he with e|e
    · norm_num [e]
    obtain ⟨i,hi',heq⟩ := mem_image.mp e
    rw [← heq]
    exact (mem_filter.mp hi').2
  intro n x
  by_cases h1 : ∀ s, f (x s) = 1
  · exact Or.inr h1
  push Not at h1
  obtain ⟨s,hs⟩ := h1
  have hmem : f (x s) ∈ h := mem_insert_of_mem (mem_image.mpr
    ⟨x s,mem_filter.mpr ⟨mem_univ _,lt_of_le_of_ne (hi _) hs⟩,rfl⟩)
  left
  refine le_trans ?_ (le_max' h _ hmem)
  rw [← prod_erase_mul _ _ (mem_univ s)]
  exact mul_le_of_le_one_left (lo _) (prod_le_one₀ (fun i _ => lo _) (fun i _ => hi _))

theorem diagonal_bound [DecidableEq a] (y : a → ℂ) (ev : a → ℝ) (q : ℝ)
    (h : ∀ i, ev i ≤ q ∨ y i = 0) :
    (star y ⬝ᵥ (diagonal (fun i => (ev i : ℂ)) *ᵥ y)).re ≤ q * mass y := by
  rw [mass_eq,mul_sum,dotProduct,Complex.re_sum]
  apply sum_le_sum
  intro i _
  have he : star (y i) * ((ev i : ℂ) * y i) =
      ((ev i * ‖y i‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul,Complex.sq_norm,Complex.normSq_eq_conj_mul_self,
      Complex.star_def,mul_left_comm]
  have hd : (diagonal (fun i => (ev i : ℂ)) *ᵥ y) i = (ev i : ℂ) * y i := by
    simp [mulVec,dotProduct,diagonal_apply]
  rw [Pi.star_apply,hd,he,Complex.ofReal_re]
  rcases h i with hi|hi
  · exact mul_le_mul_of_nonneg_right hi (sq_nonneg _)
  simp [hi]

theorem spectral_bound [DecidableEq a] (K : Rect a b) (U : M a) (f : a → ℝ)
    (hu : U * Uᴴ = 1) (hd : K * Kᴴ = U * diagonal (fun i => (f i : ℂ)) * Uᴴ)
    (y : a → ℂ) (q : ℝ) (hy : ∀ i, f i ≤ q ∨ (Uᴴ *ᵥ y) i = 0) :
    mass (Kᴴ *ᵥ y) ≤ q * mass y := by
  have h := diagonal_bound (Uᴴ *ᵥ y) f q hy
  have he : mass (Uᴴ *ᵥ y) = mass y := by
    rw [mass,star_mulVec,conjTranspose_conjTranspose,← dotProduct_mulVec,
      mulVec_mulVec,hu,one_mulVec]
    rfl
  rw [he,star_mulVec,conjTranspose_conjTranspose,← dotProduct_mulVec,
    mulVec_mulVec,mulVec_mulVec,← hd] at h
  rw [mass,star_mulVec,conjTranspose_conjTranspose,← dotProduct_mulVec,mulVec_mulVec]
  exact h

end
end AMC

-- All columns with eigenvalue one vanish against any centered observable.

namespace AMC
open Matrix Finset
open scoped ComplexOrder
noncomputable section
variable {a b j : Type} [Fintype a] [Fintype b] [Fintype j]
variable {C : j → Rect a b}

theorem geom_flat [DecidableEq a] [DecidableEq b]
    (r : Root (gram C)) (t : Root (gram (dag C)))
    (ht : (bi C).trace = 1) (ha : am (bi C) < 1)
    (v : a × a → ℂ) (hv : v ≠ 0) (c : ℝ) (hc : 0 ≤ c)
    (he : let K := matK (scaled r.U t.U C)
          (K * Kᴴ) *ᵥ v = (c : ℂ) • v) :
    c ≤ 1 ∧ (c = 1 → ∃ d : ℂ, ∀ x, v x = d * vec r.S x) := by
  rcases hc.eq_or_lt with h|h
  · subst c
    norm_num
  let B := scaled r.U t.U C
  have hx : asM v ≠ 0 := fun h0 => hv (congrArg vec h0)
  change (matK B * (matK B)ᴴ) *ᵥ vec (asM v) = _ at he
  rw [← mulVec_mulVec,matK_adj,vec_push,vec_push] at he
  obtain ⟨hc',hs⟩ := geom_eigen r t ht ha (asM v) hx c h (congrArg asM he)
  refine ⟨hc',fun he' => ?_⟩
  obtain ⟨d,hd⟩ := hs he'
  exact ⟨d,fun x => congrFun (congrArg vec hd) x⟩

theorem col_spec [DecidableEq a] {A : M a} (h : A.IsHermitian) (i : a) :
    let U := h.eigenvectorUnitary.val
    U.col i ≠ 0 ∧ A *ᵥ U.col i = (h.eigenvalues i : ℂ) • U.col i := by
  let U := h.eigenvectorUnitary.val
  have hu : Uᴴ * U = 1 := mem_unitaryGroup_iff'.mp h.eigenvectorUnitary.property
  constructor
  · intro e
    have hz : (Uᴴ * U) i i = 0 := by
      change Uᴴ.row i ⬝ᵥ U.col i = 0
      rw [e,dotProduct_zero]
    simp [hu] at hz
  have he : U.col i = (h.eigenvectorBasis i).ofLp :=
    funext fun k => h.eigenvectorUnitary_apply k i
  change A *ᵥ U.col i = (h.eigenvalues i : ℂ) • U.col i
  rw [he,h.mulVec_eigenvectorBasis]
  ext k
  simp [Complex.real_smul]

theorem orth_col {n : ℕ} (U : M (a × a)) (S : M a) (y : Fp n (a × a) → ℂ)
    (x : Fp n (a × a)) (h : ∀ i, ∃ d : ℂ, ∀ z, U z (x i) = d * vec S z)
    (hy : star (vn (pn n S)) ⬝ᵥ y = 0) : ((pn n U)ᴴ *ᵥ y) x = 0 := by
  choose d hd using h
  have he : ((pn n U)ᴴ).row x = star (∏ i, d i) • star (vn (pn n S)) := by
    funext z
    simp only [Matrix.row,conjTranspose_apply,pn,Matrix.of_apply,hd,prod_mul_distrib,
      star_mul,Pi.smul_apply,smul_eq_mul,Pi.star_apply,vn,vec]
    rw [mul_comm]
  change ((pn n U)ᴴ).row x ⬝ᵥ y = _
  rw [he,smul_dotProduct,hy,smul_zero]

theorem tensor_gap [DecidableEq a] [DecidableEq b]
    (r : Root (gram C)) (t : Root (gram (dag C)))
    (ht : (bi C).trace = 1) (ha : am (bi C) < 1) :
    ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ ∀ (n : ℕ) (y : Fp n (a × a) → ℂ),
     star (vn (pn n r.S)) ⬝ᵥ y = 0 →
     mass ((pn n (matK (scaled r.U t.U C)))ᴴ *ᵥ y) ≤ q * mass y := by
  let K := matK (scaled r.U t.U C)
  have hp := posSemidef_self_mul_conjTranspose K
  let h := hp.isHermitian
  let U := h.eigenvectorUnitary.val
  let f := h.eigenvalues
  have he (i) := geom_flat r t ht ha (U.col i) (col_spec h i).1 (f i)
    (hp.eigenvalues_nonneg i) (col_spec h i).2
  obtain ⟨q,hq,hq',hb⟩ := gap_exists f hp.eigenvalues_nonneg (fun i => (he i).1)
  refine ⟨q,hq,hq',?_⟩
  intro n y hy
  have hu : U * Uᴴ = 1 := mem_unitaryGroup_iff.mp h.eigenvectorUnitary.property
  have hd : K*Kᴴ = U * diagonal (fun i => (f i : ℂ)) * Uᴴ := h.spectral_theorem
  apply spectral_bound (pn n K) (pn n U) (fun x => ∏ s, f (x s))
  · rw [← pn_adj,← pn_mul,hu,pn_one]
  · rw [← pn_adj,← pn_mul,hd,pn_mul,pn_mul,pn_diag,pn_adj]
  intro x
  rcases hb n x with e|e
  · exact Or.inl e
  exact Or.inr (orth_col U r.S y x (fun i => (he _).2 (e i)) hy)

end
end AMC

-- The squared norm of a commutator bounds the geometric variance by the arithmetic variance.

namespace AMC
open Matrix Finset
open scoped ComplexOrder
noncomputable section
variable {a b j : Type} [Fintype a] [Fintype b] [Fintype j]
variable {C : j → Rect a b}

theorem commute_bound (S X : M a) (hs : Sᴴ = S) (hx : Xᴴ = X)
    (h : (S*S*(X*X)).trace = 1) : (S * X * S * X).trace.re ≤ 1 := by
  have he := (posSemidef_conjTranspose_mul_self (S * X - X * S)).trace_nonneg
  have ha : (X*S*(S*X)).trace = 1 := by
    rw [← Matrix.mul_assoc,Matrix.mul_assoc X S S,trace_mul_cycle,trace_mul_comm,h]
  have hb : (S*X*(X*S)).trace = 1 := by
    rw [← Matrix.mul_assoc,trace_mul_cycle,← Matrix.mul_assoc,Matrix.mul_assoc (S*S),h]
  have hc : (X*S*(X*S)).trace = (S*X*S*X).trace := by
    rw [← Matrix.mul_assoc,trace_mul_cycle,← Matrix.mul_assoc]
  rw [conjTranspose_sub,conjTranspose_mul,conjTranspose_mul,hs,hx,sub_mul,mul_sub,mul_sub,
    trace_sub,trace_sub,trace_sub,ha,hb,hc,← Matrix.mul_assoc] at he
  have hz := (Complex.nonneg_iff.mp he).1
  simp only [Complex.sub_re,Complex.one_re] at hz
  linarith

def sandwich (W X : M a) := W * X * W

theorem sandwich_h {W X : M a} (hw : Wᴴ = W) (hx : X.IsHermitian) :
    (sandwich W X)ᴴ = sandwich W X := by
  simp only [sandwich,conjTranspose_mul,hw,hx.eq,Matrix.mul_assoc]

theorem sand_mass {n : ℕ} (W X : M (Fp n a)) (hw : Wᴴ = W) (hx : X.IsHermitian)
    (ht : (W * W * (W * W) * (X*X)).trace = 1) : mass (vn (sandwich W X)) ≤ 1 := by
  rw [mass,vn_dot,sandwich_h hw hx,sandwich]
  have he : (W*X*W*(W*X*W)).trace = (W * W * X * (W * W) * X).trace := by
    rw [← Matrix.mul_assoc _ (W*X),trace_mul_comm _ W]
    simp only [Matrix.mul_assoc]
  rw [he]
  exact commute_bound _ _ (by rw [conjTranspose_mul,hw]) hx.eq ht

theorem sand_zero {n : ℕ} (W X : M (Fp n a)) (hw : Wᴴ = W)
    (ht : (W * W * (W * W) * X).trace = 0) :
    star (vn (W*W)) ⬝ᵥ vn (sandwich W X) = 0 := by
  rw [vn_dot,conjTranspose_mul,hw,sandwich,← Matrix.mul_assoc,trace_mul_comm _ W]
  simpa only [Matrix.mul_assoc] using ht

theorem unscale (r : Root (gram C)) (t : Root (gram (dag C))) :
    scaled r.W t.W (scaled r.U t.U C) = C := by
  funext i
  unfold scaled
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,r.wu,supported r,Matrix.mul_assoc,t.uw,supportedR t]

theorem sand_joint (W : M a) (Z : M b) (hw : Wᴴ = W) (hz : Zᴴ = Z)
    (B : j → Rect a b) (X : M a) (Y : M b) (hx : X.IsHermitian) :
    (X * pushM (scaled W Z B) Y).trace =
      ((sandwich W X)ᴴ * pushM B (sandwich Z Y)).trace := by
  rw [scaled_push hw hz,sandwich_h hw hx,sandwich,sandwich,
    ← Matrix.mul_assoc X,trace_mul_comm _ W]
  simp only [Matrix.mul_assoc]

end
end AMC

-- The bound is independent of the number of copies and covers empty feasible sets.

namespace AMC
open Matrix Finset
open scoped ComplexOrder
noncomputable section
variable {a b j : Type} [Fintype a] [Fintype b] [Fintype j]
variable {C : j → Rect a b}

theorem copy_factor (r : Root (gram C)) (n : ℕ) :
    pn n r.W * pn n r.W * (pn n r.W * pn n r.W) = gram (copies n C) := by
  rw [copies_gram,← pn_mul,← pn_mul,r.eq]

theorem joint_vec (r : Root (gram C)) (t : Root (gram (dag C))) {n : ℕ}
    (X : M (Fp n a)) (Y : M (Fp n b)) (hx : X.IsHermitian) (hy : Y.IsHermitian) :
    moment (bi (copies n C)) X Y =
      star ((pn n (matK (scaled r.U t.U C)))ᴴ *ᵥ vn (sandwich (pn n r.W) X)) ⬝ᵥ
        vn (sandwich (pn n t.W) Yᵀ) := by
  have h : scaled (pn n r.W) (pn n t.W) (copies n (scaled r.U t.U C)) = copies n C := by
    rw [← copies_scaled,unscale]
  rw [bi_moment _ _ _ hy,star_mulVec,conjTranspose_conjTranspose,← dotProduct_mulVec,
    vn_push,vn_dot,← sand_joint _ _ (by rw [← pn_adj,r.w]) (by rw [← pn_adj,t.w]) _ X Yᵀ hx,h]

theorem bound_feasible (r : Root (gram C)) (t : Root (gram (dag C))) {q : ℝ}
    (hq : 0 ≤ q) (n : ℕ)
    (hb : ∀ y, star (vn (pn n r.S)) ⬝ᵥ y = 0 →
        mass ((pn n (matK (scaled r.U t.U C)))ᴴ *ᵥ y) ≤ q * mass y)
    (d : ℝ) (hd : d ∈ feasible (bi (copies n C))) : d ≤ Real.sqrt q := by
  obtain ⟨X,Y,hx,hy,hz,_,hx',hy',rfl⟩ := hd
  rw [bi_left,ar_eq _ _ hx,← copy_factor r] at hx'
  rw [bi_left,← copy_factor r] at hz
  rw [bi_right,ar_eq _ _ hy] at hy'
  have hy'' : (pn n t.W * pn n t.W * (pn n t.W * pn n t.W) * (Yᵀ * Yᵀ)).trace = 1 := by
    rw [copy_factor t,← copies_dag,← transpose_mul,← transpose_moment,transpose_transpose]
    exact hy'
  have hw : (pn n r.W)ᴴ = pn n r.W := by rw [← pn_adj,r.w]
  have hv : (pn n t.W)ᴴ = pn n t.W := by rw [← pn_adj,t.w]
  have ha := sand_mass _ X hw hx hx'
  have hc := sand_mass _ Yᵀ hv hy.transpose hy''
  have he := sand_zero _ X hw hz
  rw [← pn_mul] at he
  have h := (hb _ he).trans (mul_le_of_le_one_right hq ha)
  rw [joint_vec r t X Y hx hy]
  apply Real.le_sqrt_of_sq_le
  exact (vec_CS _ _).trans ((mul_le_of_le_one_right (mass_nn _) hc).trans h)

theorem uniform_bound [DecidableEq a] [DecidableEq b] (ρ : M (a × b))
    (hp : ρ.PosSemidef) (ht : ρ.trace = 1) (ha : am ρ < 1) :
    ∃ c : ℝ, c < 1 ∧ ∀ n : ℕ, am (groupedPower n ρ) ≤ c := by
  obtain ⟨C,rfl⟩ := decomp ρ hp
  obtain ⟨r⟩ := has_root _ (gram_psd C)
  obtain ⟨t⟩ := has_root _ (gram_psd (dag C))
  obtain ⟨q,hq,hq',hb⟩ := tensor_gap r t ht ha
  refine ⟨Real.sqrt q,by nlinarith [Real.sq_sqrt hq],?_⟩
  intro n
  rw [copies_bi,am]
  rcases (feasible (bi (copies n C))).eq_empty_or_nonempty with h|h
  · rw [h,Real.sSup_empty]
    exact Real.sqrt_nonneg _
  exact csSup_le h (bound_feasible r t hq n (hb n))

theorem no_limit [DecidableEq a] [DecidableEq b] (ρ : M (a × b))
    (hp : ρ.PosSemidef) (ht : ρ.trace = 1) (ha : am ρ < 1) :
    ¬ Filter.Tendsto (fun n : ℕ => am (groupedPower n ρ)) Filter.atTop (nhds (1 : ℝ)) := by
  intro h
  obtain ⟨c,hc,hb⟩ := uniform_bound ρ hp ht ha
  exact hc.not_ge (le_of_tendsto h (Filter.Eventually.of_forall hb))

end
end AMC

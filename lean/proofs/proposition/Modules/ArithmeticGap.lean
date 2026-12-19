import FixedAlgebra

-- Use rectangular pure-state amplitudes. Bob's observable is transposed in these coordinates.

namespace AMC
open Matrix Finset
open scoped ComplexOrder
noncomputable section
variable {a b j : Type} [Fintype a] [Fintype b] [Fintype j]

def leftM (ρ : M (a × b)) : M a := Matrix.of fun i k => ∑ l, ρ (i,l) (k,l)
def rightM (ρ : M (a × b)) : M b := Matrix.of fun i k => ∑ l, ρ (l,i) (l,k)
def moment (ρ : M (a × b)) (X : M a) (Y : M b) :=
  (Matrix.kroneckerMap (· * ·) X Yᴴ * ρ).trace
def ar (A X : M a) := (Xᴴ * ((1/2 : ℂ) • (A*X + X*A))).trace
def feasible (ρ : M (a × b)) := {r : ℝ | ∃ (X : M a) (Y : M b),
  X.IsHermitian ∧ Y.IsHermitian ∧ (leftM ρ * X).trace = 0 ∧ (rightM ρ * Y).trace = 0 ∧
  ar (leftM ρ) X = 1 ∧ ar (rightM ρ) Y = 1 ∧ r = ‖moment ρ X Y‖}
def am (ρ : M (a × b)) := sSup (feasible ρ)

def bi (C : j → Rect a b) : M (a × b) := Matrix.of fun x y =>
  ∑ i, C i x.1 x.2 * star (C i y.1 y.2)
def gram (C : j → Rect a b) := ∑ i, C i * (C i)ᴴ
def dag (C : j → Rect a b) := fun i => (C i)ᴴ

theorem factorMatrix {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (u : A) (hu : 0 ≤ u) : ∃ v : A, u = v * star v :=
  CStarAlgebra.nonneg_iff_eq_mul_star_self.mp hu

open scoped MatrixOrder Matrix.Norms.L2Operator in
theorem decomp [DecidableEq a] [DecidableEq b] (ρ : M (a × b)) (h : ρ.PosSemidef) :
    ∃ C : (a × b) → Rect a b, ρ = bi C := by
  obtain ⟨B,hb⟩ := factorMatrix ρ (Matrix.nonneg_iff_posSemidef.mpr h)
  refine ⟨fun i => Matrix.of fun x y => B (x,y) i,?_⟩
  rw [hb]
  ext x y : 1
  rfl

omit [Fintype a] in
theorem bi_left (C : j → Rect a b) : leftM (bi C) = gram C := by
  ext i k : 1
  simp only [leftM,bi,Matrix.of_apply,gram,Matrix.sum_apply,Matrix.mul_apply,conjTranspose_apply]
  rw [sum_comm]

omit [Fintype b] in
theorem bi_right (C : j → Rect a b) : rightM (bi C) = (gram (dag C))ᵀ := by
  ext i k : 1
  simp only [rightM,bi,Matrix.of_apply,gram,Matrix.sum_apply,Matrix.mul_apply,conjTranspose_apply,
    dag,transpose_apply,star_star]
  rw [sum_comm]
  simp only [mul_comm]

theorem left_trace (ρ : M (a × b)) : (leftM ρ).trace = ρ.trace := by
  simp [trace,leftM,Fintype.sum_prod_type]

theorem transpose_moment (D Y : M b) : (Dᵀ * Yᵀ).trace = (D * Y).trace := by
  rw [← transpose_mul,trace_transpose,trace_mul_comm]

theorem bi_moment (C : j → Rect a b) (X : M a) (Y : M b) (hy : Y.IsHermitian) :
    moment (bi C) X Y = (X * pushM C Yᵀ).trace := by
  rw [moment,hy.eq]
  simp only [trace,diag_apply,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.kroneckerMap_apply,
    bi,Matrix.of_apply,pushM,Matrix.sum_apply,conjTranspose_apply,transpose_apply,mul_sum,sum_mul]
  apply sum_congr rfl
  intro x _
  conv_lhs => rw [sum_comm]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro z _
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro l _
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro i _
  ring

theorem ar_eq (A X : M a) (h : X.IsHermitian) : ar A X = (A * (X * X)).trace := by
  rw [ar,h.eq,Matrix.mul_smul,trace_smul,smul_eq_mul,mul_add,trace_add,
    ← Matrix.mul_assoc X A,trace_mul_cycle X A X,← Matrix.mul_assoc X X,trace_mul_cycle X X A,
    Matrix.mul_assoc A]
  ring

end
end AMC

-- The trace of a sum of squares bounds both signs of the joint moment.

namespace AMC
open Matrix Finset
open scoped ComplexOrder
noncomputable section
variable {a b j : Type} [Fintype a] [Fintype b] [Fintype j]

theorem adj_trace (C : j → Rect a b) (X : M a) (Y : M b) :
    (X * pushM C Y).trace = (pushM (dag C) X * Y).trace := by
  simp only [pushM,dag,conjTranspose_conjTranspose,Finset.mul_sum,Finset.sum_mul,trace_sum]
  apply sum_congr rfl
  intro i _
  rw [← Matrix.mul_assoc X,trace_mul_cycle]
  simp only [Matrix.mul_assoc]

omit [Fintype a] in
theorem push_one [DecidableEq b] (C : j → Rect a b) : pushM C 1 = gram C := by
  simp [pushM,gram]

theorem tr_push (C : j → Rect a b) (Y : M b) :
    (pushM C Y).trace = (gram (dag C) * Y).trace := by
  classical
  simpa [push_one] using adj_trace C 1 Y

theorem tr_move (C : j → Rect a b) (D : M a) (Y : M b)
    (h : ∀ i, D * C i = C i * Y) : (gram C * D).trace = (gram (dag C) * Y).trace := by
  classical
  rw [← tr_push,trace_mul_comm]
  have e := push_mul (H := C) (X := D) (Y := Y) (fun i => (h i).symm) 1
  rw [Matrix.mul_one,push_one] at e
  rw [e]

theorem joint_real (C : j → Rect a b) (X : M a) (Y : M b)
    (hx : X.IsHermitian) (hy : Y.IsHermitian) :
    star (X * pushM C Y).trace = (X * pushM C Y).trace := by
  rw [← trace_conjTranspose,conjTranspose_mul,push_star,hx.eq,hy.eq,trace_mul_comm]

theorem sq_bound (C : j → Rect a b) (X : M a) (Y : M b)
    (hx : X.IsHermitian) (hy : Y.IsHermitian)
    (hX : (gram C * (X*X)).trace = 1) (hY : (gram (dag C) * (Y*Y)).trace = 1) :
    (X * pushM C Y).trace.re ≤ 1 := by
  have he (i : j) :
      (X * C i - C i * Y) * (X * C i - C i * Y)ᴴ =
      X * (C i * (C i)ᴴ) * X - X * (C i * Y * (C i)ᴴ) -
      ((C i * Y * (C i)ᴴ) * X - C i * (Y * Y) * (C i)ᴴ) := by
    simp only [conjTranspose_sub,conjTranspose_mul,hx.eq,hy.eq,Matrix.sub_mul,
      Matrix.mul_sub,Matrix.mul_assoc]
    abel
  have ho : 0 ≤ (∑ i, (X * C i - C i * Y) * (X * C i - C i * Y)ᴴ).trace := by
    rw [trace_sum]
    exact sum_nonneg fun i _ => (posSemidef_self_mul_conjTranspose _).trace_nonneg
  simp_rw [he,sum_sub_distrib,← Finset.sum_mul,← Finset.mul_sum] at ho
  change 0 ≤ (X * gram C * X - X * pushM C Y - (pushM C Y * X - pushM C (Y*Y))).trace at ho
  rw [trace_sub,trace_sub,trace_sub,trace_mul_cycle,trace_mul_comm (X*X),hX,
    trace_mul_comm (pushM C Y),tr_push,hY] at ho
  have hh := (Complex.nonneg_iff.mp ho).1
  simp only [Complex.sub_re,Complex.one_re] at hh
  linarith

theorem bound_one (C : j → Rect a b) {r : ℝ} (h : r ∈ feasible (bi C)) : r ≤ 1 := by
  obtain ⟨X,Y,hx,hy,_,_,hX,hY,rfl⟩ := h
  rw [bi_left,ar_eq _ _ hx] at hX
  rw [bi_right,ar_eq _ _ hy] at hY
  have hh : (Yᵀ).IsHermitian := hy.transpose
  have hZ : (gram (dag C) * (Yᵀ * Yᵀ)).trace = 1 := by
    rw [← transpose_moment,transpose_mul,transpose_transpose]
    exact hY
  have ha := sq_bound C X Yᵀ hx hh hX hZ
  have he := sq_bound C (-X) Yᵀ hx.neg hh (by simpa using hX) hZ
  rw [neg_mul,trace_neg,Complex.neg_re] at he
  have hr := joint_real C X Yᵀ hx hh
  rw [bi_moment C X Y hy]
  have hr' : (((X * pushM C Yᵀ).trace.re : ℝ) : ℂ) = (X * pushM C Yᵀ).trace := by
    rw [Complex.re_eq_add_conj, show (starRingEnd ℂ) _ = _ from hr]
    ring
  rw [← hr',Complex.norm_real,Real.norm_eq_abs,abs_le]
  exact ⟨by linarith,ha⟩

theorem le_am (C : j → Rect a b) (h : (1 : ℝ) ∈ feasible (bi C)) : 1 ≤ am (bi C) :=
  le_csSup ⟨1,fun _ => bound_one C⟩ h

end
end AMC

-- Center both observables by the same mean and divide by their common standard deviation.

namespace AMC
open Matrix Finset
open scoped ComplexOrder
noncomputable section
variable {a b j : Type} [Fintype a] [Fintype b] [Fintype j]

theorem realizes (C : j → Rect a b) (X : M a) (Y : M b)
    (hx : X.IsHermitian) (hy : Y.IsHermitian)
    (he : ∀ i, X * C i = C i * Y) (hz : (gram C * X).trace = 0)
    (ho : (gram C * (X*X)).trace = 1) : 1 ≤ am (bi C) := by
  have hyz := (tr_move C X Y he).symm.trans hz
  have he' (i) : X * X * C i = C i * (Y * Y) := by
    rw [Matrix.mul_assoc,he,← Matrix.mul_assoc,he,Matrix.mul_assoc]
  have hyo := (tr_move C _ _ he').symm.trans ho
  apply le_am
  refine ⟨X,Yᵀ,hx,hy.transpose,by rwa [bi_left],by rwa [bi_right,transpose_moment],
    by rwa [bi_left,ar_eq _ _ hx],?_,?_⟩
  · rw [bi_right,ar_eq _ _ hy.transpose,← transpose_mul,transpose_moment,hyo]
  · classical
    have hu := push_mul (H := C) (X := X) (Y := Y) (fun i => (he i).symm) 1
    rw [Matrix.mul_one,push_one] at hu
    rw [bi_moment C X _ hy.transpose,transpose_transpose,hu,← Matrix.mul_assoc,
      trace_mul_comm,ho,norm_one]

theorem normalized (C : j → Rect a b) (X : M a) (Y : M b)
    (hx : X.IsHermitian) (hy : Y.IsHermitian) (he : ∀ i, X * C i = C i * Y)
    (hz : (gram C * X).trace = 0) (hn : (gram C * (X*X)).trace ≠ 0)
    (hp : 0 ≤ (gram C * (X*X)).trace) : 1 ≤ am (bi C) := by
  let z := (gram C * (X*X)).trace
  have hr : (z.re : ℂ) = z := Complex.ext rfl (Complex.nonneg_iff.mp hp).2
  have hpos : 0 < z.re := lt_of_le_of_ne (Complex.nonneg_iff.mp hp).1 (by
    intro h
    apply hn
    change z = 0
    rw [← hr,← h,Complex.ofReal_zero])
  let c := ((Real.sqrt z.re : ℂ))⁻¹
  have hc : star c = c := by simp [c]
  have hcs : c*c*z = 1 := by
    rw [← sq]
    unfold c
    rw [inv_pow,← Complex.ofReal_pow,Real.sq_sqrt hpos.le,hr,inv_mul_cancel₀ hn]
  apply realizes C (c • X) (c • Y)
  · exact show (c • X)ᴴ = _ by rw [conjTranspose_smul,hc,hx.eq]
  · exact show (c • Y)ᴴ = _ by rw [conjTranspose_smul,hc,hy.eq]
  · intro i
    rw [Matrix.smul_mul,he,Matrix.mul_smul]
  · rw [Matrix.mul_smul,trace_smul,hz,smul_zero]
  rw [Matrix.smul_mul,Matrix.mul_smul X,smul_smul,Matrix.mul_smul,trace_smul]
  exact hcs

theorem standardize [DecidableEq a] [DecidableEq b]
    (C : j → Rect a b) (X : M a) (Y : M b)
    (hx : X.IsHermitian) (hy : Y.IsHermitian) (he : ∀ i, X * C i = C i * Y)
    (ht : (gram C).trace = 1) (S P L : M a) (hs : Sᴴ = S) (hS : S*S = gram C)
    (hi : L*S = P) (hl : P*X = X) (hn : ¬ScalarOn P X) : 1 ≤ am (bi C) := by
  let c := (gram C * X).trace
  have hc : star c = c := by
    unfold c
    rw [← trace_conjTranspose,conjTranspose_mul,hx.eq,← hS,conjTranspose_mul,hs,trace_mul_comm]
  let Z := X - c • (1 : M a)
  have hh : Z.IsHermitian := by
    change Zᴴ = Z
    unfold Z
    rw [conjTranspose_sub,conjTranspose_smul,hc,conjTranspose_one,hx.eq]
  have htrace : (gram C * (Z*Z)).trace = ((S*Z)ᴴ * (S*Z)).trace := by
    rw [conjTranspose_mul,hs,hh.eq,← Matrix.mul_assoc (Z*S),Matrix.mul_assoc Z S S,hS,
      trace_mul_cycle,trace_mul_comm (Z*Z)]
  apply normalized C Z (Y - c • (1 : M b)) hh
  · change (Y - c • (1 : M b))ᴴ = _
    rw [conjTranspose_sub,conjTranspose_smul,hc,conjTranspose_one,hy.eq]
  · intro i
    simp only [Z,Matrix.sub_mul,Matrix.mul_sub,he,Matrix.smul_mul,Matrix.mul_smul,
      Matrix.one_mul,Matrix.mul_one]
  · simp [Z,mul_sub,ht,c]
  · rw [htrace]
    intro h
    have hz := trace_conjTranspose_mul_self_eq_zero_iff.mp h
    have e := congrArg (fun A => L * A) hz
    change L * (S * Z) = L * 0 at e
    rw [← Matrix.mul_assoc,hi,mul_zero] at e
    unfold Z at e
    rw [mul_sub,hl,Matrix.mul_smul,mul_one] at e
    exact hn ⟨c,sub_eq_zero.mp e⟩
  rw [htrace]
  exact (posSemidef_conjTranspose_mul_self _).trace_nonneg

end
end AMC

-- Construct the fourth root W and its inverse U on the support, including singular marginals.

namespace AMC
open Matrix Finset
open scoped ComplexOrder
noncomputable section
variable {a b j : Type} [Fintype a] [Fintype b] [Fintype j]

structure Root (A : M a) where
  W : M a
  U : M a
  P : M a
  w : Wᴴ = W
  u : Uᴴ = U
  p : Pᴴ = P
  eq : W * W * (W * W) = A
  wu : W*U = P
  uw : U*W = P
  pw : P*W = W
  pu : P*U = U

theorem has_root [DecidableEq a] (A : M a) (ha : A.PosSemidef) : Nonempty (Root A) := by
  let h := ha.isHermitian
  let L := Unitary.conjStarAlgAut ℂ (M a) h.eigenvectorUnitary
  let w (i : a) := Real.sqrt (Real.sqrt (h.eigenvalues i))
  let u (i : a) := (w i)⁻¹
  let p (i : a) := w i * u i
  let R (f : a → ℝ) := L (diagonal (fun i => (f i : ℂ)))
  have hh (f : a → ℝ) : (R f)ᴴ = R f := by
    change star (L _) = _
    rw [← map_star]
    have hm : star (diagonal (fun i => (f i : ℂ))) = diagonal (fun i => (f i : ℂ)) := by
      ext i j : 1
      change (diagonal (fun i => (f i : ℂ)))ᴴ i j = _
      by_cases e : i = j <;> simp [e,Ne.symm]
    rw [hm]
  have mul (f g : a → ℝ) : R f * R g = R (fun i => f i * g i) := by
    simp [R,← map_mul,diagonal_mul_diagonal]
  refine ⟨⟨R w,R u,R p,hh _,hh _,hh _,?_,mul w u,?_,?_,?_⟩⟩
  · have he : R h.eigenvalues = A := h.spectral_theorem.symm
    rw [mul,mul,← he]
    apply congrArg R
    funext i
    have hn : 0 ≤ h.eigenvalues i := ha.eigenvalues_nonneg i
    simp [w,Real.mul_self_sqrt,hn]
  · rw [mul]
    exact congrArg R (funext fun i => mul_comm _ _)
  · rw [mul]
    apply congrArg R
    funext i
    simp [p,u]
  · rw [mul]
    apply congrArg R
    funext i
    by_cases e : w i = 0 <;> simp [p,u,e]

variable {A : M a}
def Root.S (r : Root A) := r.W * r.W
def Root.L (r : Root A) := r.U * r.U
theorem Root.hs (r : Root A) : r.Sᴴ = r.S := by rw [S,conjTranspose_mul,r.w]
theorem Root.hl (r : Root A) : r.Lᴴ = r.L := by rw [L,conjTranspose_mul,r.u]
theorem Root.ps (r : Root A) : r.P * r.S = r.S := by rw [S,← Matrix.mul_assoc,r.pw]
theorem Root.pl (r : Root A) : r.P * r.L = r.L := by rw [L,← Matrix.mul_assoc,r.pu]
theorem Root.wp (r : Root A) : r.W * r.P = r.W := by
  have h := congrArg Matrix.conjTranspose r.pw
  rwa [conjTranspose_mul,r.w,r.p] at h
theorem Root.up (r : Root A) : r.U * r.P = r.U := by
  have h := congrArg Matrix.conjTranspose r.pu
  rwa [conjTranspose_mul,r.u,r.p] at h
theorem Root.ls (r : Root A) : r.L * r.S = r.P := by
  rw [L,S,Matrix.mul_assoc,← Matrix.mul_assoc r.U r.W,r.uw,r.pw,r.uw]
theorem Root.sl (r : Root A) : r.S * r.L = r.P := by
  rw [S,L,Matrix.mul_assoc,← Matrix.mul_assoc r.W r.U,r.wu,r.pu,r.wu]
theorem Root.ss (r : Root A) : r.S * r.S = A := r.eq
theorem gram_psd (C : j → Rect a b) : (gram C).PosSemidef := by
  unfold gram
  apply Matrix.posSemidef_sum
  exact fun i _ => posSemidef_self_mul_conjTranspose _

end
end AMC

-- The support identities make both variance estimates faithful on the relevant matrices.

namespace AMC
open Matrix Finset
open scoped ComplexOrder
noncomputable section
variable {a b j : Type} [Fintype a] [Fintype b] [Fintype j]
variable {C : j → Rect a b}

omit [Fintype a] [Fintype b] [Fintype j] in
theorem dag_dag (C : j → Rect a b) : dag (dag C) = C := by
  funext i
  simp [dag]

theorem supported (r : Root (gram C)) (i : j) : r.P * C i = C i := by
  classical
  let D := r.P - 1
  have he : D * gram C = 0 := by
    rw [show D * gram C = D * (r.S * r.S) from congrArg (D * ·) r.ss.symm,
      ← Matrix.mul_assoc]
    unfold D
    rw [sub_mul,r.ps,one_mul,sub_self,zero_mul]
  have hz : (∑ k, ((D * C k) * (D * C k)ᴴ).trace) = 0 := by
    have hh := congrArg (fun X : M a => (X * Dᴴ).trace) he
    simpa [gram,trace_sum,Finset.mul_sum,Finset.sum_mul,Matrix.mul_assoc] using hh
  have h0 := trace_mul_conjTranspose_self_eq_zero_iff.mp
    ((sum_eq_zero_iff_of_nonneg (fun k _ =>
      (posSemidef_self_mul_conjTranspose (D * C k)).trace_nonneg)).mp hz i (mem_univ _))
  rwa [show D = r.P - 1 from rfl,Matrix.sub_mul,Matrix.one_mul,sub_eq_zero] at h0

theorem supportedR (t : Root (gram (dag C))) (i : j) : C i * t.P = C i := by
  have h := congrArg Matrix.conjTranspose (supported t i)
  simpa [dag,t.p] using h

def side (C : j → Rect a b) (r : Root (gram C)) := fun i => r.L * C i
theorem side_eq (r : Root (gram C)) (i : j) : r.S * side C r i = C i := by
  rw [side,← Matrix.mul_assoc,r.sl,supported r]

theorem side_channel (r : Root (gram C)) (T : M b) (ht : T*T = gram (dag C)) :
    Channel r.S T (side C r) r.P := by
  refine ⟨r.hs,?_,?_,r.p,?_,?_⟩
  · have h : gram (side C r) = r.L * gram C * r.L := by
      simp only [side,gram,conjTranspose_mul,Finset.mul_sum,Finset.sum_mul,Matrix.mul_assoc]
      apply sum_congr rfl
      intro i _
      exact congrArg (fun R => r.L * (C i * ((C i)ᴴ * R))) r.hl
    change gram (side C r) = _
    rw [h,show r.L * gram C = r.L * (r.S * r.S) from congrArg (r.L * ·) r.ss.symm,
      ← Matrix.mul_assoc,r.ls,r.ps,r.sl]
  · intro i
    rw [side,← Matrix.mul_assoc,r.pl]
  · intro X
    have e : r.S * pushM (side C r) X * r.S = pushM C X := by
      unfold pushM
      rw [Finset.mul_sum,Finset.sum_mul]
      apply sum_congr rfl
      intro i _
      have he := congrArg Matrix.conjTranspose (side_eq r i)
      rw [conjTranspose_mul,r.hs] at he
      rw [← Matrix.mul_assoc,← Matrix.mul_assoc,side_eq,Matrix.mul_assoc _ _ r.S,he]
    rw [ht,← tr_push,← e,trace_mul_cycle r.S (pushM (side C r) X) r.S]
  intro X hx he
  rw [← hx,← r.ls,Matrix.mul_assoc,he,mul_zero]

theorem make_bridge (r : Root (gram C)) (t : Root (gram (dag C))) :
    Bridge r.S r.L t.S t.L (side C r) (side (dag C) t) r.P t.P := by
  refine ⟨side_channel r t.S t.ss,side_channel t r.S (by rw [dag_dag,r.ss]),r.ls,t.ls,
    r.sl,t.sl,r.pl,t.pl,r.ps,t.ps,r.hl,t.hl,?_⟩
  intro i
  have he := congrArg Matrix.conjTranspose (side_eq t i)
  rw [conjTranspose_mul,t.hs,dag,conjTranspose_conjTranspose] at he
  rw [side_eq,he]

theorem trivial_fixed [DecidableEq a] [DecidableEq b]
    (r : Root (gram C)) (t : Root (gram (dag C)))
    (ht : (bi C).trace = 1) (ha : am (bi C) < 1) (X : M a)
    (hx : X ∈ fixedSpace (side C r) (side (dag C) t)) : ScalarOn r.P X := by
  by_contra hn
  obtain ⟨D,Y,hd,hy,hns,hp,_,_,he⟩ := (make_bridge r t).perfect r.W r.w rfl ⟨X,hx,hn⟩
  simp only [side_eq] at he
  apply ha.not_ge
  exact standardize C D Y hd hy he (by rw [← bi_left,left_trace,ht]) r.S r.P r.L r.hs r.ss r.ls hp hns

end
end AMC

-- The geometric normalization intertwines the fixed-space problem with a Hilbert-Schmidt operator.

namespace AMC
open Matrix Finset
open scoped ComplexOrder
noncomputable section
variable {a b j : Type} [Fintype a] [Fintype b] [Fintype j]
variable {C : j → Rect a b}

def scaled (U : M a) (V : M b) (C : j → Rect a b) := fun i => U * C i * V

omit [Fintype j] in
theorem scaled_dag {U : M a} {V : M b} (hu : Uᴴ = U) (hv : Vᴴ = V) :
    dag (scaled U V C) = scaled V U (dag C) := by
  funext i
  simp only [dag,scaled,conjTranspose_mul,hu,hv,Matrix.mul_assoc]

theorem scaled_push {U : M a} {V : M b} (hu : Uᴴ = U) (hv : Vᴴ = V) (Y : M b) :
    pushM (scaled U V C) Y = U * pushM C (V * Y * V) * U := by
  simp only [pushM,scaled,conjTranspose_mul,hu,hv,Finset.mul_sum,Finset.sum_mul,Matrix.mul_assoc]

theorem intertwine (r : Root (gram C)) (V : M b) (hv : Vᴴ = V) (Y : M b) :
    r.U * pushM (scaled r.U V C) Y * r.U = pushM (side C r) (V * Y * V) := by
  rw [scaled_push r.u hv]
  have h : pushM (side C r) (V * Y * V) = r.L * pushM C (V * Y * V) * r.L := by
    simp only [side,pushM,Finset.mul_sum,Finset.sum_mul,conjTranspose_mul,r.hl,Matrix.mul_assoc]
  rw [h]
  simp only [Root.L,Matrix.mul_assoc]

theorem push_supported (r : Root (gram C)) (Y : M b) :
    r.P * pushM C Y * r.P = pushM C Y := by
  unfold pushM
  rw [Finset.mul_sum,Finset.sum_mul]
  apply sum_congr rfl
  intro i _
  have e := congrArg Matrix.conjTranspose (supported r i)
  rw [conjTranspose_mul,r.p] at e
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,supported r,Matrix.mul_assoc _ _ r.P,e]

theorem invert_scale (r : Root (gram C)) (V : M b) (hv : Vᴴ = V) (Y : M b) :
    r.W * pushM (scaled r.U V C) Y * r.W = pushM C (V * Y * V) := by
  rw [scaled_push r.u hv,← Matrix.mul_assoc,← Matrix.mul_assoc,r.wu,
    Matrix.mul_assoc _ r.U,r.uw,push_supported r]

theorem recovered (r : Root (gram C)) (V : M b) (hv : Vᴴ = V) (Y : M b) :
    r.W * (r.U * pushM (scaled r.U V C) Y * r.U) * r.W = pushM (scaled r.U V C) Y := by
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,r.wu,Matrix.mul_assoc _ r.U,r.uw,
    scaled_push r.u hv,← Matrix.mul_assoc,← Matrix.mul_assoc,r.pu,Matrix.mul_assoc _ r.U,r.up]

theorem geom_eigen [DecidableEq a] [DecidableEq b]
    (r : Root (gram C)) (t : Root (gram (dag C)))
    (ht : (bi C).trace = 1) (ha : am (bi C) < 1)
    (X : M a) (hx : X ≠ 0) (c : ℝ) (hc : 0 < c)
    (he : pushM (scaled r.U t.U C) (pushM (dag (scaled r.U t.U C)) X) = (c : ℂ) • X) :
    c ≤ 1 ∧ (c = 1 → ScalarOn r.S X) := by
  let Z := r.U * X * r.U
  have he' := congrArg (fun A : M a => r.U * A * r.U) he
  rw [intertwine r t.U t.u,scaled_dag r.u t.u,intertwine t r.U r.u,
    Matrix.mul_smul,Matrix.smul_mul] at he'
  have hr := recovered r t.U t.u (pushM (dag (scaled r.U t.U C)) X)
  rw [he] at hr
  simp only [Matrix.mul_smul,Matrix.smul_mul] at hr
  have hh : r.W * Z * r.W = X :=
    smul_right_injective _ (by exact_mod_cast hc.ne' : (c : ℂ) ≠ 0) hr
  have hz : Z ≠ 0 := by intro h; apply hx; rw [← hh,h,mul_zero,zero_mul]
  have hp : r.P * Z = Z := by
    unfold Z
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,r.pu]
  have hb := make_bridge r t
  have hepos : 0 < E r.S Z := lt_of_le_of_ne (energy_nn r.hs Z) fun h =>
    hz (hb.h.faithful Z hp (energy_zero r.hs h.symm))
  have heq := (hb.h.bound (pushM (side (dag C) t) Z)).trans (hb.g.bound Z)
  rw [show pushM (side C r) (pushM (side (dag C) t) Z) = (c : ℂ) • Z from he',
    energy_smul] at heq
  constructor
  · have h : c^2 ≤ 1 := (mul_le_mul_iff_left₀ hepos).mp (by simpa using heq)
    nlinarith
  intro h
  rw [h,Complex.ofReal_one,one_smul] at he'
  obtain ⟨k,hk⟩ := trivial_fixed r t ht ha Z he'
  exact ⟨k,by rw [← hh,hk,Matrix.mul_smul,Matrix.smul_mul,r.wp]; rfl⟩

end
end AMC

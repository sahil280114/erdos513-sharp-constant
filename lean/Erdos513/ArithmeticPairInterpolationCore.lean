/- Pure-coordinate interpolation for the adjacent-pair certificate.
Howe--Huffman--Kohlmeyer--Kruer, Hexagon 2611.00583v1.
Prepared with AI assistance. -/
import Erdos513.ArithmeticChiDerivatives
import Erdos513.SurrogateNormsBoxInterpolation
import Mathlib.Analysis.Normed.Module.Convex

namespace Erdos513.ArithmeticPairInterpolationCore
open Set ArithmeticRows ArithmeticChiDerivatives SurrogateParameter
noncomputable section

theorem convex_lipschitz_interpolate (ψ : ℂ → ℝ)
    (hc : ConvexOn ℝ Set.univ ψ) (hl : ∀ p q,ψ p-ψ q≤‖p-q‖)
    (u v w : ℂ) {s e : ℝ} (hs : s∈Icc (0:ℝ) 1)
    (he : ‖(1-s) • u+s • v-w‖≤e) :
    ψ w≤(1-s)*ψ u+s*ψ v+e := by
  have hh := hc.2 (Set.mem_univ u) (Set.mem_univ v)
    (sub_nonneg.mpr hs.2) hs.1 (by ring : (1-s)+s=1)
  have hg := hl w ((1-s) • u+s • v)
  rw [norm_sub_rev] at hg
  simp only [smul_eq_mul] at hh
  linarith

theorem norm_affine_le (A B : ℂ) {a b x D : ℝ}
    (hx : x∈Icc a b) (ha : ‖A+(a:ℂ)*B‖≤D) (hb : ‖A+(b:ℂ)*B‖≤D) :
    ‖A+(x:ℂ)*B‖≤D := by
  have hm : x∈segment ℝ a b := by rw [segment_eq_Icc (hx.1.trans hx.2)]; exact hx
  obtain ⟨r,s,hr,hs,hrs,he⟩ := hm
  simp only [smul_eq_mul] at he
  have hz : r • (A+(a:ℂ)*B)+s • (A+(b:ℂ)*B)=A+(x:ℂ)*B := by
    change (r:ℂ)*(A+(a:ℂ)*B)+(s:ℂ)*(A+(b:ℂ)*B)=A+(x:ℂ)*B
    have hrs' : (r:ℂ)+s=1 := by exact_mod_cast hrs
    have he' : (r:ℂ)*a+s*b=x := by exact_mod_cast he
    linear_combination A*hrs'+B*he'
  rw [←hz]
  exact ((convexOn_univ_norm : ConvexOn ℝ Set.univ (norm : ℂ → ℝ)).le_on_segment'
    (Set.mem_univ _) (Set.mem_univ _) hr hs hrs).trans (max_le ha hb)

theorem norm_power_affine_le (A B : ℂ) (n : ℕ) {a b x D : ℝ}
    (ha0 : 0≤a) (hx : x∈Icc a b)
    (ha : ‖A+(a:ℂ)^n*B‖≤D) (hb : ‖A+(b:ℂ)^n*B‖≤D) :
    ‖A+(x:ℂ)^n*B‖≤D := by
  have hm : x^n∈Icc (a^n) (b^n) :=
    ⟨pow_le_pow_left₀ ha0 hx.1 n,pow_le_pow_left₀ (ha0.trans hx.1) hx.2 n⟩
  simpa only [Complex.ofReal_pow] using norm_affine_le A B hm
    (by simpa only [Complex.ofReal_pow] using ha)
    (by simpa only [Complex.ofReal_pow] using hb)

theorem norm_two_power_affine_le (A B D : ℂ) (n : ℕ) {xl xh yl yh x y H : ℝ}
    (hxl : 0≤xl) (hyl : 0≤yl) (hx : x∈Icc xl xh) (hy : y∈Icc yl yh)
    (h00 : ‖A+(xl:ℂ)^n*(B+(yl:ℂ)^(n+1)*D)‖≤H)
    (h01 : ‖A+(xl:ℂ)^n*(B+(yh:ℂ)^(n+1)*D)‖≤H)
    (h10 : ‖A+(xh:ℂ)^n*(B+(yl:ℂ)^(n+1)*D)‖≤H)
    (h11 : ‖A+(xh:ℂ)^n*(B+(yh:ℂ)^(n+1)*D)‖≤H) :
    ‖A+(x:ℂ)^n*(B+(y:ℂ)^(n+1)*D)‖≤H := by
  apply norm_power_affine_le A (B+(y:ℂ)^(n+1)*D) n hxl hx
  · have h := norm_power_affine_le (A+(xl:ℂ)^n*B) ((xl:ℂ)^n*D) (n+1) hyl hy
      (by convert h00 using 1 <;> congr 1 <;> ring)
      (by convert h01 using 1 <;> congr 1 <;> ring)
    convert h using 1 <;> congr 1 <;> ring
  · have h := norm_power_affine_le (A+(xh:ℂ)^n*B) ((xh:ℂ)^n*D) (n+1) hyl hy
      (by convert h10 using 1 <;> congr 1 <;> ring)
      (by convert h11 using 1 <;> congr 1 <;> ring)
    convert h using 1 <;> congr 1 <;> ring

def powerDeriv (n : ℕ) (t : ℝ) : ℝ := (n:ℝ)*t^(n-1)
def powerSecond (n : ℕ) (t : ℝ) : ℝ := (n:ℝ)*(n-1:ℕ)*t^(n-2)

theorem hasDerivAt_power (n : ℕ) (t : ℝ) :
    HasDerivAt (fun t : ℝ => t^n) (powerDeriv n t) t := by
  exact hasDerivAt_pow n t

theorem hasDerivAt_powerDeriv (n : ℕ) (t : ℝ) :
    HasDerivAt (powerDeriv n) (powerSecond n t) t := by
  have h := ((hasDerivAt_id t).pow (n-1)).const_mul (n:ℝ)
  convert! h using 1 <;> dsimp [powerDeriv,powerSecond]
  rw [Nat.sub_sub]
  ring

theorem power_remainder_le (n : ℕ) {a b s : ℝ} (ha : 0≤a) (hab : a≤b)
    (hs : s∈Icc (0:ℝ) 1) :
    |(1-s)*a^n+s*b^n-(rescale a b s)^n|≤
      (b-a)^2*((n:ℝ)*(n-1:ℕ)*b^(n-2))/8 := by
  have hb (t : ℝ) (ht : t∈Icc a b) :
      ‖powerSecond n t‖≤(n:ℝ)*(n-1:ℕ)*b^(n-2) := by
    have ht0 : 0≤t := ha.trans ht.1
    rw [powerSecond,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (ha.trans ht.1) ht.2 _) (by positivity)
  simpa only [smul_eq_mul,Real.norm_eq_abs] using norm_interpolate_interval_le hab
    (fun t _ => hasDerivAt_power n t) (fun t _ => hasDerivAt_powerDeriv n t)
    (by unfold powerSecond; fun_prop) hs hb

def polynomial (A B D : ℂ) (n : ℕ) (x y : ℝ) : ℂ :=
  A+(x:ℂ)^n*(B+(y:ℂ)^(n+1)*D)
def factor (A B D E : ℂ) (n : ℕ) (x y t : ℝ) : ℂ :=
  chi t^(2*n)*polynomial A B D n x y+E

theorem power_curve_remainder (U V : ℂ) (n : ℕ) {a b s : ℝ}
    (ha : 0≤a) (hab : a≤b) (hs : s∈Icc (0:ℝ) 1) :
    ‖(1-s) • (U+(a:ℂ)^n*V)+s • (U+(b:ℂ)^n*V)-
      (U+(rescale a b s:ℂ)^n*V)‖≤
      (b-a)^2*((n:ℝ)*(n-1:ℕ)*b^(n-2))*‖V‖/8 := by
  have he : (1-s) • (U+(a:ℂ)^n*V)+s • (U+(b:ℂ)^n*V)-
      (U+(rescale a b s:ℂ)^n*V)=
      (((1-s)*a^n+s*b^n-(rescale a b s)^n:ℝ):ℂ)*V := by
    simp only [Complex.real_smul]
    push_cast
    ring
  rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  have h := mul_le_mul_of_nonneg_right (power_remainder_le n ha hab hs) (norm_nonneg V)
  convert h using 1 <;> ring

theorem factor_x_remainder (A B D E : ℂ) (n : ℕ) {a b s y t : ℝ}
    (ha : 0≤a) (hab : a≤b) (hs : s∈Icc (0:ℝ) 1) :
    ‖(1-s) • factor A B D E n a y t+s • factor A B D E n b y t-
      factor A B D E n (rescale a b s) y t‖≤
      (b-a)^2*((n:ℝ)*(n-1:ℕ)*b^(n-2))*‖B+(y:ℂ)^(n+1)*D‖/8 := by
  have h := power_curve_remainder (chi t^(2*n)*A+E)
    (chi t^(2*n)*(B+(y:ℂ)^(n+1)*D)) n ha hab hs
  have he (x : ℝ) : chi t^(2*n)*A+E+(x:ℂ)^n*(chi t^(2*n)*(B+(y:ℂ)^(n+1)*D))=
      factor A B D E n x y t := by unfold factor polynomial; ring
  simp only [he,norm_mul,norm_pow,norm_chi,one_pow,one_mul] at h
  exact h

theorem factor_y_remainder (A B D E : ℂ) (n : ℕ) {a b s x t : ℝ}
    (ha : 0≤a) (hab : a≤b) (hs : s∈Icc (0:ℝ) 1) (hx : 0≤x) :
    ‖(1-s) • factor A B D E n x a t+s • factor A B D E n x b t-
      factor A B D E n x (rescale a b s) t‖≤
      (b-a)^2*((n:ℝ)*(n+1:ℕ)*x^n*b^(n-1))*‖D‖/8 := by
  have h := power_curve_remainder (chi t^(2*n)*(A+(x:ℂ)^n*B)+E)
    (chi t^(2*n)*(x:ℂ)^n*D) (n+1) ha hab hs
  have he (y : ℝ) : chi t^(2*n)*(A+(x:ℂ)^n*B)+E+
      (y:ℂ)^(n+1)*(chi t^(2*n)*(x:ℂ)^n*D)=factor A B D E n x y t := by
    unfold factor polynomial; ring
  simp only [he,norm_mul,norm_pow,norm_chi,one_pow,one_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg hx,Nat.add_sub_cancel,Nat.add_sub_add_right] at h
  convert h using 1 <;> push_cast <;> ring

theorem factor_t_remainder (A B D E : ℂ) (n : ℕ) {a b s x y : ℝ}
    (ha : (633/1000:ℝ)≤a) (hab : a≤b) (hb : b≤87/125)
    (hs : s∈Icc (0:ℝ) 1) :
    ‖(1-s) • factor A B D E n x y a+s • factor A B D E n x y b-
      factor A B D E n x y (rescale a b s)‖≤
      (b-a)^2*((n:ℝ)^2*(4/(1+a^2))^2+3*n)*‖polynomial A B D n x y‖/8 := by
  have h := norm_interpolate_interval_le hab
    (fun t _ => hasDerivAt_chi_pow (2*n) t)
    (fun t _ => hasDerivAt_phaseDeriv (2*n) t)
    (continuous_phaseSecond (2*n)).continuousOn hs
    (fun t ht => norm_phaseSecond_le n (by linarith) ht.1 ⟨ha.trans ht.1,ht.2.trans hb⟩)
  have he : (1-s) • factor A B D E n x y a+s • factor A B D E n x y b-
      factor A B D E n x y (rescale a b s)=
      ((1-s) • chi a^(2*n)+s • chi b^(2*n)-chi (rescale a b s)^(2*n))*polynomial A B D n x y := by
    simp only [factor,Complex.real_smul]
    push_cast
    ring
  rw [he,norm_mul]
  have hh := mul_le_mul_of_nonneg_right h (norm_nonneg (polynomial A B D n x y))
  convert hh using 1 <;> ring

end
end Erdos513.ArithmeticPairInterpolationCore

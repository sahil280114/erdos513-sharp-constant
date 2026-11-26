/- The one-coordinate interpolation estimate of a transport factor
`a^(p+p'u)·b^(q+q'u)` of the ninth Table S model on a box with
`0<a_lo≤a_hi≤1`, `0<b_lo≤b_hi≤1`, `0≤u_lo≤u_hi≤1`: the pure second derivatives
are `p(p-1)a^(p-2)b^q`, `q(q-1)a^p b^(q-2)` and `(p' log a+q' log b)²a^p b^q`,
bounded by the rational quantities `secA`, `secB`, `secU`. This proves
`FactorDefect` and removes the hypothesis from the sixteen-corner box check.
Original mathematics: Howe--Huffman--Kohlmeyer--Kruer, Hexagon 2611.00583v1,
Section 8 (tex 439-440). Reused Lean foundations: Tejasvi Singh Tomar
(Apache-2.0). Prepared with AI assistance. -/
import Erdos513.SurrogateSBox9Check
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

namespace Erdos513.SurrogateSBox9
open Set SurrogateParameter SurrogateS9Model SurrogateSBoxRoots
open scoped BigOperators
noncomputable section

theorem eLo_le {c d : ℤ} {u0 u1 : ℚ} {U : ℝ} (h0 : (u0:ℝ)≤U) (h1 : U≤(u1:ℝ)) :
    ((eLo c d u0 u1:ℚ):ℝ)≤(c:ℝ)+(d:ℝ)*U := by
  unfold eLo
  split_ifs with h
  · have hd : (0:ℝ)≤(d:ℝ) := by exact_mod_cast h
    push_cast
    linarith [mul_le_mul_of_nonneg_left h0 hd]
  · have hd : (d:ℝ)≤0 := by exact_mod_cast (not_le.mp h).le
    push_cast
    linarith [mul_le_mul_of_nonpos_left h1 hd]

theorem le_eHi {c d : ℤ} {u0 u1 : ℚ} {U : ℝ} (h0 : (u0:ℝ)≤U) (h1 : U≤(u1:ℝ)) :
    (c:ℝ)+(d:ℝ)*U≤((eHi c d u0 u1:ℚ):ℝ) := by
  unfold eHi
  split_ifs with h
  · have hd : (0:ℝ)≤(d:ℝ) := by exact_mod_cast h
    push_cast
    linarith [mul_le_mul_of_nonneg_left h1 hd]
  · have hd : (d:ℝ)≤0 := by exact_mod_cast (not_le.mp h).le
    push_cast
    linarith [mul_le_mul_of_nonpos_left h0 hd]

theorem rootPow_zero_exp (d : ℕ) (y : ℚ) : rootPow d y 0=1 := by
  cases d <;> simp [rootPow]

theorem frac_eq (x u0 u1 : ℚ) (d : ℤ) :
    frac x u0 u1 d=rootPow 12 x (Int.fract ((d:ℚ)*(if 0≤d then u0 else u1))) := by
  unfold frac
  by_cases h1 : d=0
  · subst h1
    simp [rootPow_zero_exp]
  · rw [if_neg h1]
    by_cases h2 : d=8
    · subst h2
      simp
    · rw [if_neg h2]
      by_cases h3 : d=-8
      · subst h3
        simp
      · rw [if_neg h3]

theorem powUp_spec {x u0 u1 : ℚ} {c d : ℤ} (hx0 : 0<x) (hx1 : x≤1)
    (he : 0≤eLo c d u0 u1) :
    (x:ℝ)^((eLo c d u0 u1:ℚ):ℝ)≤((powUp x u0 u1 c d:ℚ):ℝ) := by
  unfold powUp
  apply rpow_le_floor_mul hx0 he
  have hf : Int.fract (eLo c d u0 u1)=Int.fract ((d:ℚ)*(if 0≤d then u0 else u1)) := by
    unfold eLo
    exact Int.fract_intCast_add c _
  rw [hf,frac_eq]
  exact rootPow_spec 12 x _ hx0 hx1 (Int.fract_nonneg _)

/-- `y^r ≤ powUp x` for `0<y≤x≤1` and `r` at least the lower exponent endpoint. -/
theorem rpow_le_powUp {x u0 u1 : ℚ} {c d : ℤ} {y r : ℝ} (hx0 : 0<x) (hx1 : x≤1)
    (hy0 : 0<y) (hyx : y≤(x:ℝ)) (he : 0≤eLo c d u0 u1)
    (hr : ((eLo c d u0 u1:ℚ):ℝ)≤r) : y^r≤((powUp x u0 u1 c d:ℚ):ℝ) := by
  have hx0' : (0:ℝ)<(x:ℝ) := by exact_mod_cast hx0
  have hx1' : (x:ℝ)≤1 := by exact_mod_cast hx1
  have he' : (0:ℝ)≤((eLo c d u0 u1:ℚ):ℝ) := by exact_mod_cast he
  calc y^r≤(x:ℝ)^r := Real.rpow_le_rpow hy0.le hyx (he'.trans hr)
    _≤(x:ℝ)^((eLo c d u0 u1:ℚ):ℝ) := Real.rpow_le_rpow_of_exponent_ge hx0' hx1' hr
    _≤((powUp x u0 u1 c d:ℚ):ℝ) := powUp_spec hx0 hx1 he

/-- `y^(r-2) ≤ powM2` for `0<x0≤y≤x1≤1` and `r` at least the lower exponent endpoint. -/
theorem rpow_sub_two_le {x0 x1 u0 u1 : ℚ} {c d : ℤ} {y r : ℝ} (h0 : 0<x0) (h01 : x0≤x1)
    (h1 : x1≤1) (hy0 : (x0:ℝ)≤y) (hy1 : y≤(x1:ℝ)) (he : 0≤eLo c d u0 u1)
    (hr : ((eLo c d u0 u1:ℚ):ℝ)≤r) : y^(r-2)≤((powM2 x0 x1 u0 u1 c d:ℚ):ℝ) := by
  have hx0 : (0:ℝ)<(x0:ℝ) := by exact_mod_cast h0
  have hy : (0:ℝ)<y := lt_of_lt_of_le hx0 hy0
  have hx1 : (x1:ℝ)≤1 := by exact_mod_cast h1
  have hy1' : y≤1 := hy1.trans hx1
  unfold powM2
  split_ifs with h2
  · have heq : eLo (c-2) d u0 u1=eLo c d u0 u1-2 := by
      unfold eLo
      push_cast
      ring
    refine rpow_le_powUp (lt_of_lt_of_le h0 h01) h1 hy hy1 (by rw [heq]; linarith) ?_
    rw [heq]
    push_cast
    linarith
  · have h2' : ((eLo c d u0 u1:ℚ):ℝ)<2 := by exact_mod_cast not_le.mp h2
    have s1 : y^(r-2)≤y^(((eLo c d u0 u1:ℚ):ℝ)-2) :=
      Real.rpow_le_rpow_of_exponent_ge hy hy1' (by linarith)
    have s2 : y^(((eLo c d u0 u1:ℚ):ℝ)-2)≤(x0:ℝ)^(((eLo c d u0 u1:ℚ):ℝ)-2) :=
      Real.rpow_le_rpow_of_nonpos hx0 hy0 (by linarith)
    have s3 : (x0:ℝ)^(((eLo c d u0 u1:ℚ):ℝ)-2)=
        (x0:ℝ)^((eLo c d u0 u1:ℚ):ℝ)/(x0:ℝ)^2 := by
      rw [Real.rpow_sub hx0,Real.rpow_two]
    have s4 := powUp_spec (c:=c) (d:=d) (u0:=u0) (u1:=u1) h0 (h01.trans h1) he
    rw [Rat.cast_div,Rat.cast_pow]
    calc y^(r-2)≤(x0:ℝ)^((eLo c d u0 u1:ℚ):ℝ)/(x0:ℝ)^2 := (s1.trans s2).trans_eq s3
      _≤((powUp x0 u0 u1 c d:ℚ):ℝ)/(x0:ℝ)^2 := div_le_div_of_nonneg_right s4 (by positivity)

theorem abs_log_le {x : ℚ} {y : ℝ} (hx0 : 0<x) (hxy : (x:ℝ)≤y) (hy1 : y≤1) :
    |Real.log y|≤((logUp 12 x:ℚ):ℝ) := by
  have hx : (0:ℝ)<(x:ℝ) := by exact_mod_cast hx0
  have hy : 0<y := lt_of_lt_of_le hx hxy
  have hx1 : x≤1 := by exact_mod_cast hxy.trans hy1
  rw [abs_of_nonpos (Real.log_nonpos hy.le hy1)]
  have h1 := Real.log_le_log hx hxy
  have h2 := logUp_spec 12 hx0 hx1
  linarith

theorem sec_le {S XQ YQ : ℚ} {P X Y : ℝ} (hP : |P|≤(S:ℝ)) (hX0 : 0≤X) (hX : X≤(XQ:ℝ))
    (hY0 : 0≤Y) (hY : Y≤(YQ:ℝ)) : |P| * X*Y≤((if S=0 then 0 else S*XQ*YQ:ℚ):ℝ) := by
  split_ifs with h
  · rw [h,Rat.cast_zero] at hP
    have h0 : |P|=0 := le_antisymm hP (abs_nonneg _)
    rw [h0,zero_mul,zero_mul,Rat.cast_zero]
  · rw [Rat.cast_mul,Rat.cast_mul]
    exact mul_le_mul (mul_le_mul hP hX hX0 ((abs_nonneg _).trans hP)) hY hY0
      (mul_nonneg ((abs_nonneg _).trans hP) (hX0.trans hX))

theorem secU_le {PA PB LL : ℚ} {Ga Gb lam : ℝ} (hGa0 : 0≤Ga) (hGa : Ga≤(PA:ℝ))
    (hGb0 : 0≤Gb) (hGb : Gb≤(PB:ℝ)) (hlam : |lam|≤(LL:ℝ)) :
    |Ga*Gb*lam*lam|≤((PA*PB*LL^2:ℚ):ℝ) := by
  have e1 : |Ga*Gb*lam*lam|=Ga*Gb*(|lam| * |lam|) := by
    rw [mul_assoc (Ga*Gb) lam lam,abs_mul (Ga*Gb) (lam*lam),abs_mul lam lam,
      abs_of_nonneg (mul_nonneg hGa0 hGb0)]
  have e2 : ((PA*PB*LL^2:ℚ):ℝ)=(PA:ℝ)*(PB:ℝ)*((LL:ℝ)*(LL:ℝ)) := by
    push_cast
    ring
  rw [e1,e2]
  exact mul_le_mul (mul_le_mul hGa hGb hGb0 (hGa0.trans hGa))
    (mul_le_mul hlam hlam (abs_nonneg _) ((abs_nonneg _).trans hlam))
    (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    (mul_nonneg (hGa0.trans hGa) (hGb0.trans hGb))

/-- **The factor estimate holds on every admissible box.** -/
theorem factorDefect {lo hi : Fin 4 → ℚ} (hbox : boxOK lo hi=true) : FactorDefect lo hi := by
  obtain ⟨⟨a0,a01,a1⟩,⟨b0,b01,b1⟩,⟨u0,u01,_⟩,_⟩ := boxOK_sound hbox
  intro e hp0 hq0 s hs i
  have a0' : (0:ℝ)<(lo 0:ℝ) := by exact_mod_cast a0
  have b0' : (0:ℝ)<(lo 1:ℝ) := by exact_mod_cast b0
  have a01' : (lo 0:ℝ)≤(hi 0:ℝ) := by exact_mod_cast a01
  have b01' : (lo 1:ℝ)≤(hi 1:ℝ) := by exact_mod_cast b01
  have u01' : (lo 2:ℝ)≤(hi 2:ℝ) := by exact_mod_cast u01
  have a1' : (hi 0:ℝ)≤1 := by exact_mod_cast a1
  have b1' : (hi 1:ℝ)≤1 := by exact_mod_cast b1
  have hA : point4 lo hi s 0 ∈ Icc (lo 0:ℝ) (hi 0:ℝ) := rescale_mem a01' (hs 0)
  have hB : point4 lo hi s 1 ∈ Icc (lo 1:ℝ) (hi 1:ℝ) := rescale_mem b01' (hs 1)
  have hU : point4 lo hi s 2 ∈ Icc (lo 2:ℝ) (hi 2:ℝ) := rescale_mem u01' (hs 2)
  have hApos : 0<point4 lo hi s 0 := lt_of_lt_of_le a0' hA.1
  have hBpos : 0<point4 lo hi s 1 := lt_of_lt_of_le b0' hB.1
  have hpL := eLo_le (c:=e.p) (d:=e.dp) hU.1 hU.2
  have hpH := le_eHi (c:=e.p) (d:=e.dp) hU.1 hU.2
  have hqL := eLo_le (c:=e.q) (d:=e.dq) hU.1 hU.2
  have hqH := le_eHi (c:=e.q) (d:=e.dq) hU.1 hU.2
  rcases fin4_cases i with rfl | rfl | rfl | rfl
  · -- coordinate `a`
    have hd : d2Q9 lo hi e 0=secA lo hi e := by simp [d2Q9]
    have hcast : (((hi 0-lo 0)^2*secA lo hi e/8:ℚ):ℝ)=
        ((hi 0:ℝ)-(lo 0:ℝ))^2*(secA lo hi e:ℝ)/8 := by
      push_cast
      ring
    rw [hd,hcast,←Real.norm_eq_abs]
    have key : ∀ pU cB : ℝ,pU=(e.p:ℝ)+(e.dp:ℝ)*point4 lo hi s 2 →
        cB=(point4 lo hi s 1)^((e.q:ℝ)+(e.dq:ℝ)*point4 lo hi s 2) →
        ‖defect (fac lo hi e) s 0‖≤((hi 0:ℝ)-(lo 0:ℝ))^2*(secA lo hi e:ℝ)/8 := by
      intro pU cB hpU hcB
      have hc0 : 0≤cB := by
        rw [hcB]
        exact Real.rpow_nonneg hBpos.le _
      have hY : cB≤((powUp (hi 1) (lo 2) (hi 2) e.q e.dq:ℚ):ℝ) := by
        rw [hcB]
        exact rpow_le_powUp (lt_of_lt_of_le b0 b01) b1 hBpos hB.2 hq0 hqL
      refine defect_line (fac lo hi e) hs 0 a01' (fun y => y^pU*cB)
        (fun y => pU*y^(pU-1)*cB) (fun y => pU*((pU-1)*y^(pU-1-1))*cB) (fun x => ?_)
        (fun y hy => (Real.hasDerivAt_rpow_const
          (Or.inl (lt_of_lt_of_le a0' hy.1).ne')).mul_const cB)
        (fun y hy => ((Real.hasDerivAt_rpow_const
          (Or.inl (lt_of_lt_of_le a0' hy.1).ne')).const_mul pU).mul_const cB)
        (fun y hy => ((((Real.hasDerivAt_rpow_const (p:=pU-1-1)
          (Or.inl (lt_of_lt_of_le a0' hy.1).ne')).const_mul (pU-1)).const_mul pU).mul_const
            cB).continuousAt.continuousWithinAt) ?_
      · simp only [fac,point4_update_self,
          point4_update_of_ne lo hi s (show (1:Fin 4)≠0 by decide),
          point4_update_of_ne lo hi s (show (2:Fin 4)≠0 by decide)]
        rw [hpU,hcB]
      · intro y hy
        have hy0 : 0<y := lt_of_lt_of_le a0' hy.1
        have hX0 : 0≤y^(pU-2) := Real.rpow_nonneg hy0.le _
        have hS := scalarSecond_spec (lo:=eLo e.p e.dp (lo 2) (hi 2))
          (hi:=eHi e.p e.dp (lo 2) (hi 2)) (p:=pU) (by rw [hpU]; exact hpL)
          (by rw [hpU]; exact hpH)
        have hX : y^(pU-2)≤((powM2 (lo 0) (hi 0) (lo 2) (hi 2) e.p e.dp:ℚ):ℝ) :=
          rpow_sub_two_le a0 a01 a1 hy.1 hy.2 hp0 (by rw [hpU]; exact hpL)
        have e1 : ‖pU*((pU-1)*y^(pU-1-1))*cB‖=|pU*(pU-1)| * y^(pU-2)*cB := by
          rw [Real.norm_eq_abs,show pU-1-1=pU-2 by ring,
            show pU*((pU-1)*y^(pU-2))*cB=(pU*(pU-1))*y^(pU-2)*cB by ring,abs_mul,abs_mul,
            abs_of_nonneg hX0,abs_of_nonneg hc0]
        exact e1.le.trans (sec_le hS hX0 hX hc0 hY)
    exact key _ _ rfl rfl
  · -- coordinate `b`
    have hd : d2Q9 lo hi e 1=secB lo hi e := by simp [d2Q9]
    have hcast : (((hi 1-lo 1)^2*secB lo hi e/8:ℚ):ℝ)=
        ((hi 1:ℝ)-(lo 1:ℝ))^2*(secB lo hi e:ℝ)/8 := by
      push_cast
      ring
    rw [hd,hcast,←Real.norm_eq_abs]
    have key : ∀ qU cA : ℝ,qU=(e.q:ℝ)+(e.dq:ℝ)*point4 lo hi s 2 →
        cA=(point4 lo hi s 0)^((e.p:ℝ)+(e.dp:ℝ)*point4 lo hi s 2) →
        ‖defect (fac lo hi e) s 1‖≤((hi 1:ℝ)-(lo 1:ℝ))^2*(secB lo hi e:ℝ)/8 := by
      intro qU cA hqU hcA
      have hc0 : 0≤cA := by
        rw [hcA]
        exact Real.rpow_nonneg hApos.le _
      have hY : cA≤((powUp (hi 0) (lo 2) (hi 2) e.p e.dp:ℚ):ℝ) := by
        rw [hcA]
        exact rpow_le_powUp (lt_of_lt_of_le a0 a01) a1 hApos hA.2 hp0 hpL
      refine defect_line (fac lo hi e) hs 1 b01' (fun y => cA*y^qU)
        (fun y => cA*(qU*y^(qU-1))) (fun y => cA*(qU*((qU-1)*y^(qU-1-1)))) (fun x => ?_)
        (fun y hy => (Real.hasDerivAt_rpow_const
          (Or.inl (lt_of_lt_of_le b0' hy.1).ne')).const_mul cA)
        (fun y hy => ((Real.hasDerivAt_rpow_const
          (Or.inl (lt_of_lt_of_le b0' hy.1).ne')).const_mul qU).const_mul cA)
        (fun y hy => ((((Real.hasDerivAt_rpow_const (p:=qU-1-1)
          (Or.inl (lt_of_lt_of_le b0' hy.1).ne')).const_mul (qU-1)).const_mul qU).const_mul
            cA).continuousAt.continuousWithinAt) ?_
      · simp only [fac,point4_update_self,
          point4_update_of_ne lo hi s (show (0:Fin 4)≠1 by decide),
          point4_update_of_ne lo hi s (show (2:Fin 4)≠1 by decide)]
        rw [hqU,hcA]
      · intro y hy
        have hy0 : 0<y := lt_of_lt_of_le b0' hy.1
        have hX0 : 0≤y^(qU-2) := Real.rpow_nonneg hy0.le _
        have hS := scalarSecond_spec (lo:=eLo e.q e.dq (lo 2) (hi 2))
          (hi:=eHi e.q e.dq (lo 2) (hi 2)) (p:=qU) (by rw [hqU]; exact hqL)
          (by rw [hqU]; exact hqH)
        have hX : y^(qU-2)≤((powM2 (lo 1) (hi 1) (lo 2) (hi 2) e.q e.dq:ℚ):ℝ) :=
          rpow_sub_two_le b0 b01 b1 hy.1 hy.2 hq0 (by rw [hqU]; exact hqL)
        have e1 : ‖cA*(qU*((qU-1)*y^(qU-1-1)))‖=|qU*(qU-1)| * cA*y^(qU-2) := by
          rw [Real.norm_eq_abs,show qU-1-1=qU-2 by ring,
            show cA*(qU*((qU-1)*y^(qU-2)))=(qU*(qU-1))*cA*y^(qU-2) by ring,abs_mul,abs_mul,
            abs_of_nonneg hX0,abs_of_nonneg hc0]
        exact e1.le.trans (sec_le hS hc0 hY hX0 hX)
    exact key _ _ rfl rfl
  · -- coordinate `u`
    have hd : d2Q9 lo hi e 2=secU lo hi e := by simp [d2Q9]
    have hcast : (((hi 2-lo 2)^2*secU lo hi e/8:ℚ):ℝ)=
        ((hi 2:ℝ)-(lo 2:ℝ))^2*(secU lo hi e:ℝ)/8 := by
      push_cast
      ring
    rw [hd,hcast,←Real.norm_eq_abs]
    have key : ∀ A Bv : ℝ,A=point4 lo hi s 0 → Bv=point4 lo hi s 1 →
        ‖defect (fac lo hi e) s 2‖≤((hi 2:ℝ)-(lo 2:ℝ))^2*(secU lo hi e:ℝ)/8 := by
      intro A Bv hAe hBe
      have hA0 : 0<A := by rw [hAe]; exact hApos
      have hB0 : 0<Bv := by rw [hBe]; exact hBpos
      have hAl : (lo 0:ℝ)≤A := by rw [hAe]; exact hA.1
      have hAu : A≤(hi 0:ℝ) := by rw [hAe]; exact hA.2
      have hBl : (lo 1:ℝ)≤Bv := by rw [hBe]; exact hB.1
      have hBu : Bv≤(hi 1:ℝ) := by rw [hBe]; exact hB.2
      have hg : ∀ U : ℝ,HasDerivAt (fun U : ℝ => Real.exp (Real.log A*((e.p:ℝ)+(e.dp:ℝ)*U)+
          Real.log Bv*((e.q:ℝ)+(e.dq:ℝ)*U)))
          (Real.exp (Real.log A*((e.p:ℝ)+(e.dp:ℝ)*U)+Real.log Bv*((e.q:ℝ)+(e.dq:ℝ)*U))*
            ((e.dp:ℝ)*Real.log A+(e.dq:ℝ)*Real.log Bv)) U := by
        intro U
        have h1 : HasDerivAt (fun U : ℝ => Real.log A*((e.p:ℝ)+(e.dp:ℝ)*U)+
            Real.log Bv*((e.q:ℝ)+(e.dq:ℝ)*U))
            ((e.dp:ℝ)*Real.log A+(e.dq:ℝ)*Real.log Bv) U := by
          have ha := (((hasDerivAt_id' U).const_mul (e.dp:ℝ)).const_add (e.p:ℝ)).const_mul
            (Real.log A)
          have hb := (((hasDerivAt_id' U).const_mul (e.dq:ℝ)).const_add (e.q:ℝ)).const_mul
            (Real.log Bv)
          convert ha.add hb using 1
          ring
        exact h1.exp
      have hgU : ∀ U : ℝ,Real.exp (Real.log A*((e.p:ℝ)+(e.dp:ℝ)*U)+
          Real.log Bv*((e.q:ℝ)+(e.dq:ℝ)*U))=
          A^((e.p:ℝ)+(e.dp:ℝ)*U)*Bv^((e.q:ℝ)+(e.dq:ℝ)*U) := by
        intro U
        rw [Real.rpow_def_of_pos hA0,Real.rpow_def_of_pos hB0,←Real.exp_add]
      refine defect_line (fac lo hi e) hs 2 u01'
        (fun U : ℝ => Real.exp (Real.log A*((e.p:ℝ)+(e.dp:ℝ)*U)+
          Real.log Bv*((e.q:ℝ)+(e.dq:ℝ)*U)))
        (fun U : ℝ => Real.exp (Real.log A*((e.p:ℝ)+(e.dp:ℝ)*U)+
          Real.log Bv*((e.q:ℝ)+(e.dq:ℝ)*U))*((e.dp:ℝ)*Real.log A+(e.dq:ℝ)*Real.log Bv))
        (fun U : ℝ => Real.exp (Real.log A*((e.p:ℝ)+(e.dp:ℝ)*U)+
          Real.log Bv*((e.q:ℝ)+(e.dq:ℝ)*U))*((e.dp:ℝ)*Real.log A+(e.dq:ℝ)*Real.log Bv)*
            ((e.dp:ℝ)*Real.log A+(e.dq:ℝ)*Real.log Bv))
        (fun x => ?_) (fun U _ => hg U) (fun U _ => (hg U).mul_const _)
        (fun U _ => (((hg U).mul_const _).mul_const _).continuousAt.continuousWithinAt) ?_
      · simp only [fac,point4_update_self,
          point4_update_of_ne lo hi s (show (0:Fin 4)≠2 by decide),
          point4_update_of_ne lo hi s (show (1:Fin 4)≠2 by decide)]
        rw [hgU,hAe,hBe]
      · intro U hU'
        have hXa : A^((e.p:ℝ)+(e.dp:ℝ)*U)≤((powUp (hi 0) (lo 2) (hi 2) e.p e.dp:ℚ):ℝ) :=
          rpow_le_powUp (lt_of_lt_of_le a0 a01) a1 hA0 hAu hp0 (eLo_le hU'.1 hU'.2)
        have hXb : Bv^((e.q:ℝ)+(e.dq:ℝ)*U)≤((powUp (hi 1) (lo 2) (hi 2) e.q e.dq:ℚ):ℝ) :=
          rpow_le_powUp (lt_of_lt_of_le b0 b01) b1 hB0 hBu hq0 (eLo_le hU'.1 hU'.2)
        have hla : |Real.log A|≤((logUp 12 (lo 0):ℚ):ℝ) := abs_log_le a0 hAl (hAu.trans a1')
        have hlb : |Real.log Bv|≤((logUp 12 (lo 1):ℚ):ℝ) := abs_log_le b0 hBl (hBu.trans b1')
        have hcst : ((((|e.dp|:ℤ):ℚ)*logUp 12 (lo 0)+((|e.dq|:ℤ):ℚ)*logUp 12 (lo 1):ℚ):ℝ)=
            |(e.dp:ℝ)| * ((logUp 12 (lo 0):ℚ):ℝ)+|(e.dq:ℝ)| * ((logUp 12 (lo 1):ℚ):ℝ) := by
          rw [Rat.cast_add,Rat.cast_mul,Rat.cast_mul,Rat.cast_intCast,Rat.cast_intCast,
            Int.cast_abs,Int.cast_abs]
        have hlam : |(e.dp:ℝ)*Real.log A+(e.dq:ℝ)*Real.log Bv|≤
            ((((|e.dp|:ℤ):ℚ)*logUp 12 (lo 0)+((|e.dq|:ℤ):ℚ)*logUp 12 (lo 1):ℚ):ℝ) := by
          rw [hcst]
          calc |(e.dp:ℝ)*Real.log A+(e.dq:ℝ)*Real.log Bv|
              ≤|(e.dp:ℝ)*Real.log A|+|(e.dq:ℝ)*Real.log Bv| := abs_add_le _ _
            _=|(e.dp:ℝ)| * |Real.log A|+|(e.dq:ℝ)| * |Real.log Bv| := by rw [abs_mul,abs_mul]
            _≤|(e.dp:ℝ)| * ((logUp 12 (lo 0):ℚ):ℝ)+|(e.dq:ℝ)| * ((logUp 12 (lo 1):ℚ):ℝ) :=
              add_le_add (mul_le_mul_of_nonneg_left hla (abs_nonneg _))
                (mul_le_mul_of_nonneg_left hlb (abs_nonneg _))
        have hfin : |A^((e.p:ℝ)+(e.dp:ℝ)*U)*Bv^((e.q:ℝ)+(e.dq:ℝ)*U)*
            ((e.dp:ℝ)*Real.log A+(e.dq:ℝ)*Real.log Bv)*
            ((e.dp:ℝ)*Real.log A+(e.dq:ℝ)*Real.log Bv)|≤((secU lo hi e:ℚ):ℝ) := by
          unfold secU
          split_ifs with hz
          · have hl0 : (e.dp:ℝ)*Real.log A+(e.dq:ℝ)*Real.log Bv=0 := by
              rw [hz.1,hz.2]
              simp
            rw [hl0]
            simp
          · exact secU_le (Real.rpow_nonneg hA0.le _) hXa (Real.rpow_nonneg hB0.le _) hXb hlam
        have e1 : ‖Real.exp (Real.log A*((e.p:ℝ)+(e.dp:ℝ)*U)+
            Real.log Bv*((e.q:ℝ)+(e.dq:ℝ)*U))*((e.dp:ℝ)*Real.log A+(e.dq:ℝ)*Real.log Bv)*
            ((e.dp:ℝ)*Real.log A+(e.dq:ℝ)*Real.log Bv)‖=
            |A^((e.p:ℝ)+(e.dp:ℝ)*U)*Bv^((e.q:ℝ)+(e.dq:ℝ)*U)*
            ((e.dp:ℝ)*Real.log A+(e.dq:ℝ)*Real.log Bv)*
            ((e.dp:ℝ)*Real.log A+(e.dq:ℝ)*Real.log Bv)| := by
          rw [hgU,Real.norm_eq_abs]
        exact e1.le.trans hfin
    exact key _ _ rfl rfl
  · -- coordinate `t`: the factor does not depend on it
    have hd : d2Q9 lo hi e 3=0 := by simp [d2Q9]
    rw [hd,defect_indep (fac lo hi e) s 3 (fun x => by
      simp only [fac,point4_update_of_ne lo hi s (show (0:Fin 4)≠3 by decide),
        point4_update_of_ne lo hi s (show (1:Fin 4)≠3 by decide),
        point4_update_of_ne lo hi s (show (2:Fin 4)≠3 by decide)])]
    simp

theorem boxCheck16_boxOK (lo hi : Fin 4 → ℚ) (r : Raw)
    (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 : Fin 4 → ℚ)
    (f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 : ℚ)
    (hcheck : boxCheck16 lo hi r p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15
      f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15=true) : boxOK lo hi=true := by
  simp only [boxCheck16,Bool.and_eq_true] at hcheck
  exact hcheck.1.2

/-- **The fixed row has positive margin on the whole box.** -/
theorem boxCheck_margin16 (lo hi : Fin 4 → ℚ) (r : Raw)
    (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 : Fin 4 → ℚ)
    (f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 : ℚ)
    (hcheck : boxCheck16 lo hi r p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15
      f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15=true)
    (h0 : (f0:ℝ)≤margin9 r (fun i => (p0 i:ℝ)))
    (h1 : (f1:ℝ)≤margin9 r (fun i => (p1 i:ℝ)))
    (h2 : (f2:ℝ)≤margin9 r (fun i => (p2 i:ℝ)))
    (h3 : (f3:ℝ)≤margin9 r (fun i => (p3 i:ℝ)))
    (h4 : (f4:ℝ)≤margin9 r (fun i => (p4 i:ℝ)))
    (h5 : (f5:ℝ)≤margin9 r (fun i => (p5 i:ℝ)))
    (h6 : (f6:ℝ)≤margin9 r (fun i => (p6 i:ℝ)))
    (h7 : (f7:ℝ)≤margin9 r (fun i => (p7 i:ℝ)))
    (h8 : (f8:ℝ)≤margin9 r (fun i => (p8 i:ℝ)))
    (h9 : (f9:ℝ)≤margin9 r (fun i => (p9 i:ℝ)))
    (h10 : (f10:ℝ)≤margin9 r (fun i => (p10 i:ℝ)))
    (h11 : (f11:ℝ)≤margin9 r (fun i => (p11 i:ℝ)))
    (h12 : (f12:ℝ)≤margin9 r (fun i => (p12 i:ℝ)))
    (h13 : (f13:ℝ)≤margin9 r (fun i => (p13 i:ℝ)))
    (h14 : (f14:ℝ)≤margin9 r (fun i => (p14 i:ℝ)))
    (h15 : (f15:ℝ)≤margin9 r (fun i => (p15 i:ℝ))) :
    ∀ p : Fin 4 → ℝ,(∀ i,(lo i:ℝ)≤p i ∧ p i≤(hi i:ℝ)) → 0<margin9 r p :=
  boxCheck_margin16_of lo hi r p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15
    f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
    (factorDefect (boxCheck16_boxOK lo hi r p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15
      f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 hcheck)) hcheck
    h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15

/-- **Soundness of the sixteen-corner box check.** From sixteen kernel-checked
corner margins of one row and one Boolean, every real point of the closed
`(a,b,u,t)` box carries a complex raw row (the fixed row) with strictly
positive margin. -/
theorem boxCheck_sound16 (lo hi : Fin 4 → ℚ) (r : Raw)
    (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 : Fin 4 → ℚ)
    (f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 : ℚ)
    (hcheck : boxCheck16 lo hi r p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15
      f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15=true)
    (h0 : (f0:ℝ)≤margin9 r (fun i => (p0 i:ℝ)))
    (h1 : (f1:ℝ)≤margin9 r (fun i => (p1 i:ℝ)))
    (h2 : (f2:ℝ)≤margin9 r (fun i => (p2 i:ℝ)))
    (h3 : (f3:ℝ)≤margin9 r (fun i => (p3 i:ℝ)))
    (h4 : (f4:ℝ)≤margin9 r (fun i => (p4 i:ℝ)))
    (h5 : (f5:ℝ)≤margin9 r (fun i => (p5 i:ℝ)))
    (h6 : (f6:ℝ)≤margin9 r (fun i => (p6 i:ℝ)))
    (h7 : (f7:ℝ)≤margin9 r (fun i => (p7 i:ℝ)))
    (h8 : (f8:ℝ)≤margin9 r (fun i => (p8 i:ℝ)))
    (h9 : (f9:ℝ)≤margin9 r (fun i => (p9 i:ℝ)))
    (h10 : (f10:ℝ)≤margin9 r (fun i => (p10 i:ℝ)))
    (h11 : (f11:ℝ)≤margin9 r (fun i => (p11 i:ℝ)))
    (h12 : (f12:ℝ)≤margin9 r (fun i => (p12 i:ℝ)))
    (h13 : (f13:ℝ)≤margin9 r (fun i => (p13 i:ℝ)))
    (h14 : (f14:ℝ)≤margin9 r (fun i => (p14 i:ℝ)))
    (h15 : (f15:ℝ)≤margin9 r (fun i => (p15 i:ℝ))) :
    ∀ p : Fin 4 → ℝ,(∀ i,(lo i:ℝ)≤p i ∧ p i≤(hi i:ℝ)) →
      ∃ raw : Fin 3 → Index → ℂ,0<complexMargin9 raw p :=
  boxCheck_sound16_of lo hi r p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15
    f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
    (factorDefect (boxCheck16_boxOK lo hi r p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15
      f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 hcheck)) hcheck
    h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15

end
end Erdos513.SurrogateSBox9

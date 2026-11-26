/- Kernel-efficient integer sample energies by Kronecker packing.
A dot product of two digit vectors is read off as one base-`2^128` digit of a
single product of two packed naturals, so the kernel performs a handful of
accelerated natural-number operations per sample instead of a loop. Everything
is proved equal to the semantic sample of `SurrogateIntegerQuadrature`.
Original mathematics: Howe--Huffman--Kohlmeyer--Kruer, Hexagon 2611.00583v1.
Prepared with AI assistance. -/
import Erdos513.SurrogateFastSamples

namespace Erdos513.SurrogateKronecker
open Certificates Certificates.IntervalKernel SurrogateIntegerQuadrature
open scoped BigOperators

def beta : ℕ := 2^128
def bm1 : ℕ := 2^128-1

theorem beta_eq : beta=bm1+1 := by norm_num [beta,bm1]
theorem beta_pos : 0<beta := by norm_num [beta]

/-- Little-endian base-`beta` value of a digit list. -/
def packL : List ℕ → ℕ
  | [] => 0
  | x::xs => x+beta*packL xs

def dotL : List ℕ → List ℕ → ℕ
  | x::xs,y::ys => x*y+dotL xs ys
  | _,_ => 0

/-- `1+beta+...+beta^(n-1)`. -/
def geom : ℕ → ℕ
  | 0 => 0
  | n+1 => 1+beta*geom n

theorem geom_identity (n : ℕ) : bm1*geom n+1=beta^n := by
  induction n with
  | zero => simp [geom]
  | succ n ih =>
    rw [pow_succ,←ih,geom]
    simp only [beta_eq]
    ring

theorem packL_append_singleton (l : List ℕ) (y : ℕ) :
    packL (l++[y])=packL l+y*beta^l.length := by
  induction l with
  | nil => simp [packL]
  | cons x l ih =>
    simp only [List.cons_append,packL,ih,List.length_cons,pow_succ]
    ring

theorem mul_packL_le (x Q : ℕ) (l : List ℕ) (h : ∀ y∈l,x*y≤Q) :
    x*packL l≤Q*geom l.length := by
  induction l with
  | nil => simp [packL,geom]
  | cons y l ih =>
    have h1 := h y (List.mem_cons_self ..)
    have h2 := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
    simp only [packL,List.length_cons,geom]
    calc x*(y+beta*packL l)=x*y+beta*(x*packL l) := by ring
      _≤Q+beta*(Q*geom l.length) := Nat.add_le_add h1 (Nat.mul_le_mul_left _ h2)
      _=Q*(1+beta*geom l.length) := by ring

theorem dotL_le (Q : ℕ) : ∀ (xs ys : List ℕ),(∀ x∈xs,∀ y∈ys,x*y≤Q) →
    dotL xs ys≤xs.length*Q := by
  intro xs
  induction xs with
  | nil => intro ys _; simp [dotL]
  | cons x xs ih =>
    intro ys h
    cases ys with
    | nil => simp [dotL]
    | cons y ys =>
      have h1 := h x (List.mem_cons_self ..) y (List.mem_cons_self ..)
      have h2 := ih ys (fun a ha b hb =>
        h a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))
      simp only [dotL,List.length_cons]
      calc x*y+dotL xs ys≤Q+xs.length*Q := Nat.add_le_add h1 h2
        _=(xs.length+1)*Q := by ring

/-- The product of a packed list with a reverse-packed list, split at the
digit carrying the dot product. -/
theorem kron_core (Q : ℕ) : ∀ (xs ys : List ℕ),xs.length=ys.length →
    (∀ x∈xs,∀ y∈ys,x*y≤Q) →
    ∃ H lo : ℕ,packL xs*packL ys.reverse*beta=
        H*beta^(xs.length+1)+dotL xs ys*beta^xs.length+lo ∧
      lo≤xs.length*Q*geom xs.length := by
  intro xs
  induction xs with
  | nil =>
    intro ys hlen _
    have hy : ys=[] := List.eq_nil_of_length_eq_zero (by simpa using hlen.symm)
    subst hy
    exact ⟨0,0,by simp [packL,dotL],by simp⟩
  | cons x xs ih =>
    intro ys hlen h
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      have hlen' : xs.length=ys.length := by simpa using hlen
      obtain ⟨H,lo,hEq,hlo⟩ := ih ys hlen'
        (fun a ha b hb => h a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))
      have hx : x*packL ys.reverse≤Q*geom xs.length := by
        have h0 := mul_packL_le x Q ys.reverse (fun b hb => h x (List.mem_cons_self ..) b
          (List.mem_cons_of_mem _ (List.mem_reverse.mp hb)))
        rw [List.length_reverse,←hlen'] at h0
        exact h0
      refine ⟨H+y*packL xs,beta*(x*packL ys.reverse+lo),?_,?_⟩
      · rw [List.reverse_cons,packL_append_singleton,List.length_reverse,←hlen']
        simp only [packL,dotL,List.length_cons]
        calc (x+beta*packL xs)*(packL ys.reverse+y*beta^xs.length)*beta
            =x*packL ys.reverse*beta+x*y*beta^(xs.length+1)+
              beta*(packL xs*packL ys.reverse*beta)+y*packL xs*beta^(xs.length+1+1) := by ring
          _=x*packL ys.reverse*beta+x*y*beta^(xs.length+1)+
              beta*(H*beta^(xs.length+1)+dotL xs ys*beta^xs.length+lo)+
              y*packL xs*beta^(xs.length+1+1) := by rw [hEq]
          _=(H+y*packL xs)*beta^(xs.length+1+1)+(x*y+dotL xs ys)*beta^(xs.length+1)+
              beta*(x*packL ys.reverse+lo) := by ring
      · simp only [List.length_cons,geom]
        have h1 : x*packL ys.reverse+lo≤(xs.length+1)*Q*geom xs.length := by
          calc x*packL ys.reverse+lo≤Q*geom xs.length+xs.length*Q*geom xs.length :=
                Nat.add_le_add hx hlo
            _=(xs.length+1)*Q*geom xs.length := by ring
        calc beta*(x*packL ys.reverse+lo)≤beta*((xs.length+1)*Q*geom xs.length) :=
              Nat.mul_le_mul_left _ h1
          _≤(xs.length+1)*Q+beta*((xs.length+1)*Q*geom xs.length) := Nat.le_add_left _ _
          _=(xs.length+1)*Q*(1+beta*geom xs.length) := by ring

/-- One digit of one product is the dot product. -/
theorem kron_dot (xs ys : List ℕ) (hlen : xs.length=ys.length) (L : ℕ)
    (hL : xs.length=L+1) (Q : ℕ) (hQ : ∀ x∈xs,∀ y∈ys,x*y≤Q) (hsmall : (L+1)*Q≤bm1) :
    packL xs*packL ys.reverse/beta^L%beta=dotL xs ys := by
  obtain ⟨H,lo,hEq,hlo⟩ := kron_core Q xs ys hlen hQ
  rw [hL] at hEq hlo
  have hd : dotL xs ys<beta := by
    have h0 := dotL_le Q xs ys hQ
    rw [hL] at h0
    calc dotL xs ys≤(L+1)*Q := h0
      _≤bm1 := hsmall
      _<beta := by rw [beta_eq]; exact Nat.lt_succ_self _
  have hlo' : lo<beta^(L+1) := by
    calc lo≤(L+1)*Q*geom (L+1) := hlo
      _≤bm1*geom (L+1) := Nat.mul_le_mul_right _ hsmall
      _<bm1*geom (L+1)+1 := Nat.lt_succ_self _
      _=beta^(L+1) := geom_identity (L+1)
  have hb : 0<beta := beta_pos
  have h1 : packL xs*packL ys.reverse/beta^L=
      (packL xs*packL ys.reverse*beta)/beta^(L+1) := by
    rw [pow_succ,Nat.mul_div_mul_right _ _ hb]
  have h2 : H*beta^(L+1+1)+dotL xs ys*beta^(L+1)+lo=
      lo+(dotL xs ys+H*beta)*beta^(L+1) := by ring
  rw [h1,hEq,h2,Nat.add_mul_div_right _ _ (pow_pos hb _),Nat.div_eq_of_lt hlo',Nat.zero_add,
    Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hd]

/-! ### Signed Gaussian-integer dot products -/

def pos (x : ℤ) : ℕ := x.toNat
def neg (x : ℤ) : ℕ := (-x).toNat

theorem pos_sub_neg (x : ℤ) : (pos x:ℤ)-(neg x:ℤ)=x := by unfold pos neg; omega
theorem pos_le (x : ℤ) : pos x≤x.natAbs := by unfold pos; omega
theorem neg_le (x : ℤ) : neg x≤x.natAbs := by unfold neg; omega

/-- Four digits per coefficient: `re⁺, re⁻, im⁺, im⁻`. -/
def coeffDigits : List GI → List ℕ
  | [] => []
  | c::cs => pos c.re::neg c.re::pos c.im::neg c.im::coeffDigits cs
/-- Root digits pairing to the positive part of the real sum. -/
def rootDigits1 : List GI → List ℕ
  | [] => []
  | w::ws => pos w.re::neg w.re::neg w.im::pos w.im::rootDigits1 ws
/-- Root digits pairing to the negative part of the real sum. -/
def rootDigits2 : List GI → List ℕ
  | [] => []
  | w::ws => neg w.re::pos w.re::pos w.im::neg w.im::rootDigits2 ws
/-- Root digits pairing to the positive part of the imaginary sum. -/
def rootDigits3 : List GI → List ℕ
  | [] => []
  | w::ws => pos w.im::neg w.im::pos w.re::neg w.re::rootDigits3 ws
/-- Root digits pairing to the negative part of the imaginary sum. -/
def rootDigits4 : List GI → List ℕ
  | [] => []
  | w::ws => neg w.im::pos w.im::neg w.re::pos w.re::rootDigits4 ws

def dotGI : List GI → List GI → GI
  | c::cs,w::ws => ⟨(c.mul w).re+(dotGI cs ws).re,(c.mul w).im+(dotGI cs ws).im⟩
  | _,_ => ⟨0,0⟩

theorem dot_re : ∀ (cs ws : List GI),
    ((dotL (coeffDigits cs) (rootDigits1 ws):ℕ):ℤ)-
      ((dotL (coeffDigits cs) (rootDigits2 ws):ℕ):ℤ)=(dotGI cs ws).re := by
  intro cs
  induction cs with
  | nil => intro ws; simp [coeffDigits,dotL,dotGI]
  | cons c cs ih =>
    intro ws
    cases ws with
    | nil => simp [coeffDigits,rootDigits1,rootDigits2,dotL,dotGI]
    | cons w ws =>
      have h := ih ws
      have ha := pos_sub_neg c.re
      have hb := pos_sub_neg c.im
      have hu := pos_sub_neg w.re
      have hv := pos_sub_neg w.im
      simp only [coeffDigits,rootDigits1,rootDigits2,dotL,dotGI,GI.mul]
      push_cast
      linear_combination ((pos w.re:ℤ)-(neg w.re:ℤ))*ha+c.re*hu-
        ((pos w.im:ℤ)-(neg w.im:ℤ))*hb-c.im*hv+h

theorem dot_im : ∀ (cs ws : List GI),
    ((dotL (coeffDigits cs) (rootDigits3 ws):ℕ):ℤ)-
      ((dotL (coeffDigits cs) (rootDigits4 ws):ℕ):ℤ)=(dotGI cs ws).im := by
  intro cs
  induction cs with
  | nil => intro ws; simp [coeffDigits,dotL,dotGI]
  | cons c cs ih =>
    intro ws
    cases ws with
    | nil => simp [coeffDigits,rootDigits3,rootDigits4,dotL,dotGI]
    | cons w ws =>
      have h := ih ws
      have ha := pos_sub_neg c.re
      have hb := pos_sub_neg c.im
      have hu := pos_sub_neg w.re
      have hv := pos_sub_neg w.im
      simp only [coeffDigits,rootDigits3,rootDigits4,dotL,dotGI,GI.mul]
      push_cast
      linear_combination ((pos w.im:ℤ)-(neg w.im:ℤ))*ha+c.re*hv+
        ((pos w.re:ℤ)-(neg w.re:ℤ))*hb+c.im*hu+h

theorem length_coeffDigits (cs : List GI) : (coeffDigits cs).length=4*cs.length := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp only [coeffDigits,List.length_cons,ih]; omega

theorem length_rootDigits1 (ws : List GI) : (rootDigits1 ws).length=4*ws.length := by
  induction ws with
  | nil => rfl
  | cons c cs ih => simp only [rootDigits1,List.length_cons,ih]; omega
theorem length_rootDigits2 (ws : List GI) : (rootDigits2 ws).length=4*ws.length := by
  induction ws with
  | nil => rfl
  | cons c cs ih => simp only [rootDigits2,List.length_cons,ih]; omega
theorem length_rootDigits3 (ws : List GI) : (rootDigits3 ws).length=4*ws.length := by
  induction ws with
  | nil => rfl
  | cons c cs ih => simp only [rootDigits3,List.length_cons,ih]; omega
theorem length_rootDigits4 (ws : List GI) : (rootDigits4 ws).length=4*ws.length := by
  induction ws with
  | nil => rfl
  | cons c cs ih => simp only [rootDigits4,List.length_cons,ih]; omega

theorem rootDigits1_le (m : ℕ) (ws : List GI) (h : ∀ w∈ws,w.re.natAbs≤m ∧ w.im.natAbs≤m) :
    ∀ y∈rootDigits1 ws,y≤m := by
  induction ws with
  | nil => intro y hy; simp [rootDigits1] at hy
  | cons w ws ih =>
    intro y hy
    have hw := h w (List.mem_cons_self ..)
    simp only [rootDigits1,List.mem_cons] at hy
    rcases hy with rfl|rfl|rfl|rfl|hy
    · exact (pos_le _).trans hw.1
    · exact (neg_le _).trans hw.1
    · exact (neg_le _).trans hw.2
    · exact (pos_le _).trans hw.2
    · exact ih (fun z hz => h z (List.mem_cons_of_mem _ hz)) y hy
theorem rootDigits2_le (m : ℕ) (ws : List GI) (h : ∀ w∈ws,w.re.natAbs≤m ∧ w.im.natAbs≤m) :
    ∀ y∈rootDigits2 ws,y≤m := by
  induction ws with
  | nil => intro y hy; simp [rootDigits2] at hy
  | cons w ws ih =>
    intro y hy
    have hw := h w (List.mem_cons_self ..)
    simp only [rootDigits2,List.mem_cons] at hy
    rcases hy with rfl|rfl|rfl|rfl|hy
    · exact (neg_le _).trans hw.1
    · exact (pos_le _).trans hw.1
    · exact (pos_le _).trans hw.2
    · exact (neg_le _).trans hw.2
    · exact ih (fun z hz => h z (List.mem_cons_of_mem _ hz)) y hy
theorem rootDigits3_le (m : ℕ) (ws : List GI) (h : ∀ w∈ws,w.re.natAbs≤m ∧ w.im.natAbs≤m) :
    ∀ y∈rootDigits3 ws,y≤m := by
  induction ws with
  | nil => intro y hy; simp [rootDigits3] at hy
  | cons w ws ih =>
    intro y hy
    have hw := h w (List.mem_cons_self ..)
    simp only [rootDigits3,List.mem_cons] at hy
    rcases hy with rfl|rfl|rfl|rfl|hy
    · exact (pos_le _).trans hw.2
    · exact (neg_le _).trans hw.2
    · exact (pos_le _).trans hw.1
    · exact (neg_le _).trans hw.1
    · exact ih (fun z hz => h z (List.mem_cons_of_mem _ hz)) y hy
theorem rootDigits4_le (m : ℕ) (ws : List GI) (h : ∀ w∈ws,w.re.natAbs≤m ∧ w.im.natAbs≤m) :
    ∀ y∈rootDigits4 ws,y≤m := by
  induction ws with
  | nil => intro y hy; simp [rootDigits4] at hy
  | cons w ws ih =>
    intro y hy
    have hw := h w (List.mem_cons_self ..)
    simp only [rootDigits4,List.mem_cons] at hy
    rcases hy with rfl|rfl|rfl|rfl|hy
    · exact (neg_le _).trans hw.2
    · exact (pos_le _).trans hw.2
    · exact (neg_le _).trans hw.1
    · exact (pos_le _).trans hw.1
    · exact ih (fun z hz => h z (List.mem_cons_of_mem _ hz)) y hy

/-! ### Energies -/

def energyNat (z : GI) : ℕ := z.re.natAbs^2+z.im.natAbs^2

theorem energyNat_cast (z : GI) :
    ((energyNat z:ℕ):ℤ)=SurrogateIntegerSamples.componentEnergy z := by
  simp [energyNat,SurrogateIntegerSamples.componentEnergy,Int.natCast_natAbs,sq_abs]

def dist (p n : ℕ) : ℕ := p-n+(n-p)

theorem dist_eq (p n : ℕ) : dist p n=((p:ℤ)-(n:ℤ)).natAbs := by unfold dist; omega

/-- Digit 75 of a product of two 76-digit packed numbers. -/
def kd (P R : ℕ) : ℕ := P*R/beta^75%beta

def kronEnergy (P : ℕ) (R : ℕ×ℕ×ℕ×ℕ) : ℕ :=
  (dist (kd P R.1) (kd P R.2.1))^2+(dist (kd P R.2.2.1) (kd P R.2.2.2))^2

def rowPack (ws : List GI) : ℕ×ℕ×ℕ×ℕ :=
  (packL (rootDigits1 ws).reverse,packL (rootDigits2 ws).reverse,
    packL (rootDigits3 ws).reverse,packL (rootDigits4 ws).reverse)

theorem small76 : (75+1)*(2^64*2^56)≤bm1 := by norm_num [bm1]

theorem kronEnergy_eq (cs ws : List GI) (hc : cs.length=19) (hw : ws.length=19)
    (hcd : ∀ x∈coeffDigits cs,x≤2^64)
    (hwd : ∀ w∈ws,w.re.natAbs≤2^56 ∧ w.im.natAbs≤2^56) :
    kronEnergy (packL (coeffDigits cs)) (rowPack ws)=energyNat (dotGI cs ws) := by
  have hlc : (coeffDigits cs).length=75+1 := by rw [length_coeffDigits,hc]
  have hQ (ys : List ℕ) (hy : ∀ y∈ys,y≤2^56) :
      ∀ x∈coeffDigits cs,∀ y∈ys,x*y≤2^64*2^56 :=
    fun x hx y hyy => Nat.mul_le_mul (hcd x hx) (hy y hyy)
  have k1 := kron_dot (coeffDigits cs) (rootDigits1 ws)
    (by rw [length_coeffDigits,length_rootDigits1,hc,hw]) 75 hlc _
    (hQ _ (rootDigits1_le _ ws hwd)) small76
  have k2 := kron_dot (coeffDigits cs) (rootDigits2 ws)
    (by rw [length_coeffDigits,length_rootDigits2,hc,hw]) 75 hlc _
    (hQ _ (rootDigits2_le _ ws hwd)) small76
  have k3 := kron_dot (coeffDigits cs) (rootDigits3 ws)
    (by rw [length_coeffDigits,length_rootDigits3,hc,hw]) 75 hlc _
    (hQ _ (rootDigits3_le _ ws hwd)) small76
  have k4 := kron_dot (coeffDigits cs) (rootDigits4 ws)
    (by rw [length_coeffDigits,length_rootDigits4,hc,hw]) 75 hlc _
    (hQ _ (rootDigits4_le _ ws hwd)) small76
  simp only [kronEnergy,rowPack,kd,k1,k2,k3,k4,dist_eq,dot_re,dot_im,energyNat]

/-! ### Root rows and the semantic sample -/

def rowGI (j : ℕ) : List GI :=
  List.ofFn (fun n : Fin 19 => SurrogateFastSamples.rootN ((n.val*j)%512))

theorem dotGI_ofFn : ∀ (M : ℕ) (p w : Fin M → GI),
    dotGI (List.ofFn p) (List.ofFn w)=
      ⟨∑ n : Fin M,((p n).mul (w n)).re,∑ n : Fin M,((p n).mul (w n)).im⟩ := by
  intro M
  induction M with
  | zero => intro p w; simp [dotGI]
  | succ M ih =>
    intro p w
    rw [List.ofFn_succ,List.ofFn_succ]
    simp only [dotGI]
    rw [ih (fun i => p i.succ) (fun i => w i.succ),Fin.sum_univ_succ,Fin.sum_univ_succ]

theorem dotGI_row {c : ℕ} (p : Fin c → Fin 19 → GI) (j : ZMod 512) (i : Fin c) :
    dotGI (List.ofFn (p i)) (rowGI j.val)=sample p SurrogateRoots512.roots j i := by
  unfold rowGI sample
  rw [dotGI_ofFn]
  have hr (n : Fin 19) : SurrogateFastSamples.rootN ((n.val*j.val)%512)=
      SurrogateRoots512.roots (((n.val:ℕ):ZMod 512)*j) := by
    rw [SurrogateFastSamples.rootN_mod]
    congr 1
    rw [Nat.cast_mul,ZMod.natCast_zmod_val]
  simp only [hr]

theorem rootN_small : ∀ k : Fin 512,(SurrogateFastSamples.rootN k.val).re.natAbs≤2^41 ∧
    (SurrogateFastSamples.rootN k.val).im.natAbs≤2^41 := by decide +kernel

theorem rowGI_bound (j : ℕ) : ∀ w∈rowGI j,w.re.natAbs≤2^56 ∧ w.im.natAbs≤2^56 := by
  intro w hw
  simp only [rowGI,List.mem_ofFn] at hw
  obtain ⟨n,rfl⟩ := hw
  have h := rootN_small ⟨(n.val*j)%512,Nat.mod_lt _ (by norm_num)⟩
  exact ⟨h.1.trans (by norm_num),h.2.trans (by norm_num)⟩

/-- The semantic table of packed root rows; certificates use a literal copy. -/
def rowTable : List (ℕ×ℕ×ℕ×ℕ) := (List.range 512).map (fun j => rowPack (rowGI j))

/-- Total of a natural-number sample bound over all 512 samples. -/
def natTotal {c : ℕ} (rows : List (ℕ×ℕ×ℕ×ℕ)) (nb : (Fin c → ℕ) → ℕ) (packs : Fin c → ℕ) : ℕ :=
  (rows.map (fun R => nb (fun i => kronEnergy (packs i) R))).sum

theorem natTotal_eq {c : ℕ} (nb : (Fin c → ℕ) → ℕ) (p : Fin c → Fin 19 → GI)
    (hd : ∀ i,∀ x∈coeffDigits (List.ofFn (p i)),x≤2^64) :
    ((natTotal rowTable nb (fun i => packL (coeffDigits (List.ofFn (p i)))):ℕ):ℤ)=
      sampleSum p SurrogateRoots512.roots
        (fun z => ((nb (fun i => energyNat (z i)):ℕ):ℤ)) := by
  unfold natTotal rowTable sampleSum
  rw [List.map_map,SurrogateFastSamples.list_range_sum,Nat.cast_sum]
  change ∑ j : Fin 512,((nb (fun i => kronEnergy (packL (coeffDigits (List.ofFn (p i))))
      (rowPack (rowGI j.val))):ℕ):ℤ)=
    ∑ j : ZMod 512,((nb (fun i => energyNat (sample p SurrogateRoots512.roots j i)):ℕ):ℤ)
  apply Finset.sum_congr rfl
  intro j _
  have he : (fun i => kronEnergy (packL (coeffDigits (List.ofFn (p i)))) (rowPack (rowGI j.val)))=
      (fun i => energyNat (sample p SurrogateRoots512.roots j i)) := by
    funext i
    rw [kronEnergy_eq _ _ (List.length_ofFn) (by rw [rowGI,List.length_ofFn]) (hd i)
      (rowGI_bound _)]
    exact congrArg energyNat (dotGI_row p j i)
  rw [he]

end Erdos513.SurrogateKronecker

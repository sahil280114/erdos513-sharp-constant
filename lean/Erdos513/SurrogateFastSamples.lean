/- Kernel-efficient evaluation of the integer Fourier sample sums on the shared
512-point grid. Lists and additive index stepping replace finite-type sums;
the result is proved equal to the semantic `sampleSum`, so no certificate
depends on the evaluation strategy.
Original mathematics: Howe--Huffman--Kohlmeyer--Kruer, Hexagon 2611.00583v1.
Prepared with AI assistance. -/
import Erdos513.SurrogateIntegerQuadrature
import Erdos513.Certificates.SurrogateRoots512

namespace Erdos513.SurrogateFastSamples
open Certificates Certificates.IntervalKernel Certificates.IntervalKernel.Annotated
open SurrogateIntegerQuadrature
open scoped BigOperators

/-- Root-table lookup on natural indices. -/
def rootN (k : ℕ) : GI := SurrogateRoots512.rootTable.get GI.zero k

theorem rootN_mod (k : ℕ) : rootN (k%512)=SurrogateRoots512.roots (k:ZMod 512) := by
  unfold rootN SurrogateRoots512.roots
  rw [ZMod.val_natCast]

/-- `Σ_n c_n·root(idx+n·j)` with the index reduced modulo 512 at every step. -/
def dot (j : ℕ) : List GI → ℕ → ℤ → ℤ → GI
  | [],_,re,im => ⟨re,im⟩
  | c::cs,idx,re,im =>
      dot j cs ((idx+j)%512)
        (re+(c.re*(rootN idx).re-c.im*(rootN idx).im))
        (im+(c.re*(rootN idx).im+c.im*(rootN idx).re))

theorem dot_ofFn (j : ℕ) : ∀ (M : ℕ) (p : Fin M → GI) (idx : ℕ) (_ : idx<512) (re im : ℤ),
    dot j (List.ofFn p) idx re im=
      ⟨re+∑ n : Fin M,((p n).mul (rootN ((idx+n.val*j)%512))).re,
        im+∑ n : Fin M,((p n).mul (rootN ((idx+n.val*j)%512))).im⟩ := by
  intro M
  induction M with
  | zero =>
    intro p idx _ re im
    simp [dot]
  | succ M ih =>
    intro p idx hidx re im
    rw [List.ofFn_succ]
    simp only [dot]
    rw [ih (fun i => p i.succ) ((idx+j)%512) (Nat.mod_lt _ (by norm_num)),
      Fin.sum_univ_succ,Fin.sum_univ_succ]
    have h0 : (idx+(0:Fin (M+1)).val*j)%512=idx := by
      simp only [Fin.val_zero,Nat.zero_mul,Nat.add_zero]
      exact Nat.mod_eq_of_lt hidx
    have hs (n : Fin M) : ((idx+j)%512+n.val*j)%512=(idx+n.succ.val*j)%512 := by
      have he : n.succ.val*j=n.val*j+j := by
        rw [Fin.val_succ]
        ring
      rw [he]
      omega
    simp only [h0,hs,GI.mul]
    congr 1 <;> ring

/-- The `j`-th integer sample of every component. -/
def sampleFast {c : ℕ} (coeffs : Fin c → List GI) (j : ℕ) (i : Fin c) : GI :=
  dot j (coeffs i) 0 0 0

theorem sampleFast_eq {c M : ℕ} (p : Fin c → Fin M → GI) (j : ZMod 512) :
    sampleFast (fun i => List.ofFn (p i)) j.val=sample p SurrogateRoots512.roots j := by
  funext i
  unfold sampleFast sample
  rw [dot_ofFn j.val M (p i) 0 (by norm_num)]
  have hr (n : Fin M) : rootN ((n.val*j.val)%512)=
      SurrogateRoots512.roots (((n.val:ℕ):ZMod 512)*j) := by
    rw [rootN_mod]
    congr 1
    rw [Nat.cast_mul,ZMod.natCast_zmod_val]
  simp only [zero_add,hr]

theorem list_range_sum {α : Type*} [AddCommMonoid α] (g : ℕ → α) (n : ℕ) :
    ((List.range n).map g).sum=∑ i : Fin n,g i.val := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ,List.map_append,List.sum_append,ih,Fin.sum_univ_castSucc]; simp

/-- The whole sample total, evaluated with lists. -/
def total {c : ℕ} (bound : (Fin c → GI) → ℤ) (coeffs : Fin c → List GI) : ℤ :=
  ((List.range 512).map (fun j => bound (sampleFast coeffs j))).sum

theorem total_eq {c M : ℕ} (bound : (Fin c → GI) → ℤ) (p : Fin c → Fin M → GI) :
    total bound (fun i => List.ofFn (p i))=
      sampleSum p SurrogateRoots512.roots bound := by
  unfold total sampleSum
  rw [list_range_sum]
  change ∑ j : Fin 512,bound (sampleFast (fun i => List.ofFn (p i)) j.val)=
    ∑ j : ZMod 512,bound (sample p SurrogateRoots512.roots j)
  apply Finset.sum_congr rfl
  intro j _
  exact congrArg bound (sampleFast_eq p j)

end Erdos513.SurrogateFastSamples

/- Exact Gaussian-rational disk and ordering checks for Table K leaves.
Howe--Huffman--Kohlmeyer--Kruer, Hexagon 2611.00583v1.
Prepared with AI assistance. -/
import Erdos513.ArithmeticPairDisk
import Erdos513.ArithmeticSectorProducts
import Erdos513.LocalizationGeometry
import Erdos513.Certificates.RationalComplex
import Erdos513.Certificates.RationalBoxCover

namespace Erdos513.Certificates.ArithmeticKDiskChecker
open ArithmeticRows ArithmeticSectorSupport RationalBoxCover

def center : RationalComplex := ⟨-191206/1000000,204897/1000000⟩
def ray (t : ℚ) : RationalComplex := (RationalComplex.chi t).pow 2
def point (x t : ℚ) : RationalComplex := (⟨x,0⟩ : RationalComplex).mul (ray t)
def distanceSq (x t : ℚ) : ℚ := RationalComplex.normSq ((point x t).add center.neg)

@[simp] theorem center_val : center.val=LocalizationGeometry.center := by
  apply Complex.ext <;> norm_num [center,RationalComplex.val,LocalizationGeometry.center]
@[simp] theorem ray_val (t : ℚ) : (ray t).val=chi (t:ℝ)^2 := by simp [ray]
@[simp] theorem point_val (x t : ℚ) : (point x t).val=(x:ℂ)*chi (t:ℝ)^2 := by
  simp only [point,RationalComplex.val_mul,ray_val]
  congr 1
  apply Complex.ext <;> simp [RationalComplex.val]

@[simp] theorem distanceSq_cast (x t : ℚ) :
    (distanceSq x t:ℝ)=‖(x:ℂ)*chi (t:ℝ)^2-LocalizationGeometry.center‖^2 := by
  simp [distanceSq,sub_eq_add_neg]

theorem point_le (x t : ℚ) (h : distanceSq x t≤1/1600) :
    ‖(x:ℂ)*chi (t:ℝ)^2-LocalizationGeometry.center‖≤(1/40:ℝ) := by
  have hs := (Rat.cast_le (K:=ℝ)).mpr h
  rw [distanceSq_cast] at hs
  norm_num at hs
  nlinarith [norm_nonneg ((x:ℂ)*chi (t:ℝ)^2-LocalizationGeometry.center)]

def rectangleCheck (xl xh tl th : ℚ) : Bool :=
  decide (0≤xl ∧ 0≤tl ∧ th≤1 ∧
    0<RationalComplex.cross (ray tl) (ray th) ∧
    0≤RationalComplex.dot center (ray tl) ∧ 0≤RationalComplex.dot center (ray th) ∧
    distanceSq xl tl≤1/1600 ∧ distanceSq xl th≤1/1600 ∧
    distanceSq xh tl≤1/1600 ∧ distanceSq xh th≤1/1600)

theorem rectangle_check_sound (xl xh tl th : ℚ) (h : rectangleCheck xl xh tl th=true)
    (x t : ℝ) (hx : x∈Set.Icc (xl:ℝ) (xh:ℝ)) (ht : t∈Set.Icc (tl:ℝ) (th:ℝ)) :
    ‖(x:ℂ)*chi t^2-LocalizationGeometry.center‖≤(1/40:ℝ) := by
  simp only [rectangleCheck,decide_eq_true_eq] at h
  obtain ⟨hxl,htl,hth,hcross,hcl,hcr,h00,h01,h10,h11⟩ := h
  have hxl' : (0:ℝ)≤xl := by exact_mod_cast hxl
  have htl' : (0:ℝ)≤tl := by exact_mod_cast htl
  have hth' : (th:ℝ)≤1 := by exact_mod_cast hth
  have hcross' : 0<cross (chi (tl:ℝ)^2) (chi (th:ℝ)^2) := by
    have hh := (Rat.cast_lt (K:=ℝ)).mpr hcross
    simpa using hh
  have hcl' : 0≤dot LocalizationGeometry.center (chi (tl:ℝ)^2) := by
    have hh := (Rat.cast_le (K:=ℝ)).mpr hcl
    simpa using hh
  have hcr' : 0≤dot LocalizationGeometry.center (chi (th:ℝ)^2) := by
    have hh := (Rat.cast_le (K:=ℝ)).mpr hcr
    simpa using hh
  apply ArithmeticPairDisk.polar_rectangle_disk
    (by simp [norm_pow]) (by simp [norm_pow]) (by simp [norm_pow]) hcross'
    (chi_square_inSector htl' hth' ht) hcl' hcr' hxl' hx (by norm_num)
  · simpa using point_le xl tl h00
  · simpa using point_le xl th h01
  · simpa using point_le xh tl h10
  · simpa using point_le xh th h11

def diskCheck (b : Box 4) : Bool :=
  rectangleCheck (b.lower 0) (b.upper 0) (b.lower 1) (b.upper 1) &&
    rectangleCheck (b.lower 2) (b.upper 2) (b.lower 3) (b.upper 3)
def orderCheck (b : Box 4) : Bool := decide (b.upper 2<b.lower 0)

theorem disk_check_sound (b : Box 4) (h : diskCheck b=true)
    (v : Fin 4 → ℝ) (hv : b.Contains v) :
    ‖(v 0:ℂ)*chi (v 1)^2-LocalizationGeometry.center‖≤(1/40:ℝ) ∧
    ‖(v 2:ℂ)*chi (v 3)^2-LocalizationGeometry.center‖≤(1/40:ℝ) := by
  simp only [diskCheck,Bool.and_eq_true] at h
  exact ⟨rectangle_check_sound _ _ _ _ h.1 _ _ (hv 0) (hv 1),
    rectangle_check_sound _ _ _ _ h.2 _ _ (hv 2) (hv 3)⟩

theorem order_check_sound (b : Box 4) (h : orderCheck b=true)
    (v : Fin 4 → ℝ) (hv : b.Contains v) : v 2<v 0 := by
  simp only [orderCheck,decide_eq_true_eq] at h
  have h' : (b.upper 2:ℝ)<b.lower 0 := by exact_mod_cast h
  exact (hv 2).2.trans_lt (h'.trans_le (hv 0).1)

end Erdos513.Certificates.ArithmeticKDiskChecker

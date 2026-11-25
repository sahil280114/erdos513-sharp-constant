import Erdos513.Certificates.ArithmeticA1Data

set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

namespace Erdos513.Certificates.ArithmeticA1Data
open ArithmeticRowsIntervals EndpointInterval ArithmeticRows

def expectedMoments (i : Fin 49) : List ComplexBox :=
  (List.range 13).map (fun j : ℕ => momentBox exponent (rows i) 0 ((j:ℤ)-6))

theorem moments00_checked : expectedMoments 0=momentIntervals 0 := by decide +kernel
theorem moments01_checked : expectedMoments 1=momentIntervals 1 := by decide +kernel
theorem moments02_checked : expectedMoments 2=momentIntervals 2 := by decide +kernel
theorem moments03_checked : expectedMoments 3=momentIntervals 3 := by decide +kernel
theorem moments04_checked : expectedMoments 4=momentIntervals 4 := by decide +kernel
theorem moments05_checked : expectedMoments 5=momentIntervals 5 := by decide +kernel
theorem moments06_checked : expectedMoments 6=momentIntervals 6 := by decide +kernel
theorem moments07_checked : expectedMoments 7=momentIntervals 7 := by decide +kernel
theorem moments08_checked : expectedMoments 8=momentIntervals 8 := by decide +kernel
theorem moments09_checked : expectedMoments 9=momentIntervals 9 := by decide +kernel
theorem moments10_checked : expectedMoments 10=momentIntervals 10 := by decide +kernel
theorem moments11_checked : expectedMoments 11=momentIntervals 11 := by decide +kernel
theorem moments12_checked : expectedMoments 12=momentIntervals 12 := by decide +kernel
theorem moments13_checked : expectedMoments 13=momentIntervals 13 := by decide +kernel
theorem moments14_checked : expectedMoments 14=momentIntervals 14 := by decide +kernel
theorem moments15_checked : expectedMoments 15=momentIntervals 15 := by decide +kernel
theorem moments16_checked : expectedMoments 16=momentIntervals 16 := by decide +kernel
theorem moments17_checked : expectedMoments 17=momentIntervals 17 := by decide +kernel
theorem moments18_checked : expectedMoments 18=momentIntervals 18 := by decide +kernel
theorem moments19_checked : expectedMoments 19=momentIntervals 19 := by decide +kernel
theorem moments20_checked : expectedMoments 20=momentIntervals 20 := by decide +kernel
theorem moments21_checked : expectedMoments 21=momentIntervals 21 := by decide +kernel
theorem moments22_checked : expectedMoments 22=momentIntervals 22 := by decide +kernel
theorem moments23_checked : expectedMoments 23=momentIntervals 23 := by decide +kernel
theorem moments24_checked : expectedMoments 24=momentIntervals 24 := by decide +kernel
theorem moments25_checked : expectedMoments 25=momentIntervals 25 := by decide +kernel
theorem moments26_checked : expectedMoments 26=momentIntervals 26 := by decide +kernel
theorem moments27_checked : expectedMoments 27=momentIntervals 27 := by decide +kernel
theorem moments28_checked : expectedMoments 28=momentIntervals 28 := by decide +kernel
theorem moments29_checked : expectedMoments 29=momentIntervals 29 := by decide +kernel
theorem moments30_checked : expectedMoments 30=momentIntervals 30 := by decide +kernel
theorem moments31_checked : expectedMoments 31=momentIntervals 31 := by decide +kernel
theorem moments32_checked : expectedMoments 32=momentIntervals 32 := by decide +kernel
theorem moments33_checked : expectedMoments 33=momentIntervals 33 := by decide +kernel
theorem moments34_checked : expectedMoments 34=momentIntervals 34 := by decide +kernel
theorem moments35_checked : expectedMoments 35=momentIntervals 35 := by decide +kernel
theorem moments36_checked : expectedMoments 36=momentIntervals 36 := by decide +kernel
theorem moments37_checked : expectedMoments 37=momentIntervals 37 := by decide +kernel
theorem moments38_checked : expectedMoments 38=momentIntervals 38 := by decide +kernel
theorem moments39_checked : expectedMoments 39=momentIntervals 39 := by decide +kernel
theorem moments40_checked : expectedMoments 40=momentIntervals 40 := by decide +kernel
theorem moments41_checked : expectedMoments 41=momentIntervals 41 := by decide +kernel
theorem moments42_checked : expectedMoments 42=momentIntervals 42 := by decide +kernel
theorem moments43_checked : expectedMoments 43=momentIntervals 43 := by decide +kernel
theorem moments44_checked : expectedMoments 44=momentIntervals 44 := by decide +kernel
theorem moments45_checked : expectedMoments 45=momentIntervals 45 := by decide +kernel
theorem moments46_checked : expectedMoments 46=momentIntervals 46 := by decide +kernel
theorem moments47_checked : expectedMoments 47=momentIntervals 47 := by decide +kernel
theorem moments48_checked : expectedMoments 48=momentIntervals 48 := by decide +kernel

theorem all_moments_checked (i : Fin 49) : expectedMoments i=momentIntervals i := by
  fin_cases i
  · exact moments00_checked
  · exact moments01_checked
  · exact moments02_checked
  · exact moments03_checked
  · exact moments04_checked
  · exact moments05_checked
  · exact moments06_checked
  · exact moments07_checked
  · exact moments08_checked
  · exact moments09_checked
  · exact moments10_checked
  · exact moments11_checked
  · exact moments12_checked
  · exact moments13_checked
  · exact moments14_checked
  · exact moments15_checked
  · exact moments16_checked
  · exact moments17_checked
  · exact moments18_checked
  · exact moments19_checked
  · exact moments20_checked
  · exact moments21_checked
  · exact moments22_checked
  · exact moments23_checked
  · exact moments24_checked
  · exact moments25_checked
  · exact moments26_checked
  · exact moments27_checked
  · exact moments28_checked
  · exact moments29_checked
  · exact moments30_checked
  · exact moments31_checked
  · exact moments32_checked
  · exact moments33_checked
  · exact moments34_checked
  · exact moments35_checked
  · exact moments36_checked
  · exact moments37_checked
  · exact moments38_checked
  · exact moments39_checked
  · exact moments40_checked
  · exact moments41_checked
  · exact moments42_checked
  · exact moments43_checked
  · exact moments44_checked
  · exact moments45_checked
  · exact moments46_checked
  · exact moments47_checked
  · exact moments48_checked

end Erdos513.Certificates.ArithmeticA1Data

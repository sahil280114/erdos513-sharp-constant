import Erdos513.Certificates.PlateauPData

/-! Exact covered-domain certificate for Section 6's radial Schur test P.
The generated data are untrusted; all finite acceptance claims are checked
by the kernel, and the complete rectangular cover is proved explicitly. -/

set_option maxRecDepth 300000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Erdos513.Certificates.PlateauP
open Erdos513.Certificates.IntervalKernel


theorem cover (c u : ℝ) (hc : c ∈ Set.Icc (-1:ℝ) 0) (hu : u ∈ Set.Icc (-1:ℝ) 1) :
    ∃ k : Fin 80, WithinLeaf k c u := by
  by_cases h0 : u ≤ (0:ℝ)
  ·
    by_cases h1 : c ≤ (((-1) / 2):ℝ)
    ·
      by_cases h2 : u ≤ (((-1) / 2):ℝ)
      ·
        refine ⟨⟨0,by decide⟩,?_⟩
        norm_num [WithinLeaf,range,allRanges]
        constructor <;> constructor <;> linarith [hc.1,hc.2,hu.1,hu.2]
      ·
        by_cases h3 : c ≤ (((-3) / 4):ℝ)
        ·
          by_cases h4 : u ≤ (((-1) / 4):ℝ)
          ·
            refine ⟨⟨1,by decide⟩,?_⟩
            norm_num [WithinLeaf,range,allRanges]
            constructor <;> constructor <;> linarith [hc.1,hc.2,hu.1,hu.2]
          ·
            refine ⟨⟨2,by decide⟩,?_⟩
            norm_num [WithinLeaf,range,allRanges]
            constructor <;> constructor <;> linarith [hc.1,hc.2,hu.1,hu.2]
        ·
          by_cases h4 : u ≤ (((-1) / 4):ℝ)
          ·
            refine ⟨⟨3,by decide⟩,?_⟩
            norm_num [WithinLeaf,range,allRanges]
            constructor <;> constructor <;> linarith [hc.1,hc.2,hu.1,hu.2]
          ·
            by_cases h5 : c ≤ (((-5) / 8):ℝ)
            ·
              refine ⟨⟨4,by decide⟩,?_⟩
              norm_num [WithinLeaf,range,allRanges]
              constructor <;> constructor <;> linarith [hc.1,hc.2,hu.1,hu.2]
            ·
              by_cases h6 : u ≤ (((-1) / 8):ℝ)
              ·
                refine ⟨⟨5,by decide⟩,?_⟩
                norm_num [WithinLeaf,range,allRanges]
                constructor <;> constructor <;> linarith [hc.1,hc.2,hu.1,hu.2]
              ·
                refine ⟨⟨6,by decide⟩,?_⟩
                norm_num [WithinLeaf,range,allRanges]
                constructor <;> constructor <;> linarith [hc.1,hc.2,hu.1,hu.2]
    ·
      by_cases h2 : u ≤ (((-1) / 2):ℝ)
      ·
        refine ⟨⟨7,by decide⟩,?_⟩
        norm_num [WithinLeaf,range,allRanges]
        constructor <;> constructor <;> linarith [hc.1,hc.2,hu.1,hu.2]
      ·
        by_cases h3 : c ≤ (((-1) / 4):ℝ)
        ·
          by_cases h4 : u ≤ (((-1) / 4):ℝ)
          ·
            refine ⟨⟨8,by decide⟩,?_⟩
            norm_num [WithinLeaf,range,allRanges]
            constructor <;> constructor <;> linarith [hc.1,hc.2,hu.1,hu.2]
          ·
            by_cases h5 : c ≤ (((-3) / 8):ℝ)
            ·
              by_cases h6 : u ≤ (((-1) / 8):ℝ)
              ·
                refine ⟨⟨9,by decide⟩,?_⟩
                norm_num [WithinLeaf,range,allRanges]
                constructor <;> constructor <;> linarith [hc.1,hc.2,hu.1,hu.2]
              ·
                by_cases h7 : c ≤ (((-7) / 16):ℝ)
                ·
                  refine ⟨⟨10,by decide⟩,?_⟩
                  norm_num [WithinLeaf,range,allRanges]
                  constructor <;> constructor <;> linarith [hc.1,hc.2,hu.1,hu.2]
                ·
                  by_cases h8 : u ≤ (((-1) / 16):ℝ)
                  ·
                    refine ⟨⟨11,by decide⟩,?_⟩
                    norm_num [WithinLeaf,range,allRanges]
                    constructor <;> constructor <;> linarith [hc.1,hc.2,hu.1,hu.2]
                  ·
                    refine ⟨⟨12,by decide⟩,?_⟩
                    norm_num [WithinLeaf,range,allRanges]
                    constructor <;> constructor <;> linarith [hc.1,hc.2,hu.1,hu.2]
            ·
              by_cases h6 : u ≤ (((-1) / 8):ℝ)
              ·
                refine ⟨⟨13,by decide⟩,?_⟩
                norm_num [WithinLeaf,range,allRanges]
                constructor <;> constructor <;> linarith [hc.1,hc.2,hu.1,hu.2]
              ·
                by_cases h7 : c ≤ (((-5) / 16):ℝ)
                ·
                  by_cases h8 : u ≤ (((-1) / 16):ℝ)
                  ·
                    refine ⟨⟨14,by decide⟩,?_⟩
                    norm_num [WithinLeaf,range,allRanges]
                    constructor <;> constructor <;> linarith [hc.1,hc.2,hu.1,hu.2]
                  ·
                    by_cases h9 : c ≤ (((-11) / 32):ℝ)
                    ·
                      refine ⟨⟨15,by decide⟩,?_⟩
                      norm_num [WithinLeaf,range,allRanges]
                      constructor <;> constructor <;> linarith [hc.1,hc.2,hu.1,hu.2]
                    ·
                      by_cases h10 : u ≤ (((-1) / 32):ℝ)
                      ·
                        refine ⟨⟨16,by decide⟩,?_⟩
                        norm_num [WithinLeaf,range,allRanges]
                        constructor <;> constructor <;> linarith [hc.1,hc.2,hu.1,hu.2]
                      ·
                        refine ⟨⟨17,by decide⟩,?_⟩
                        norm_num [WithinLeaf,range,allRanges]
                        constructor <;> constructor <;> linarith [hc.1,hc.2,hu.1,hu.2]
                ·
                  by_cases h8 : u ≤ (((-1) / 16):ℝ)
                  ·
                    refine ⟨⟨18,by decide⟩,?_⟩
                    norm_num [WithinLeaf,range,allRanges]
                    constructor <;> constructor <;> linarith [hc.1,hc.2,hu.1,hu.2]
                  ·
                    by_cases h9 : c ≤ (((-9) / 32):ℝ)
                    ·
                      by_cases h10 : u ≤ (((-1) / 32):ℝ)
                      ·
                        refine ⟨⟨19,by decide⟩,?_⟩
                        norm_num [WithinLeaf,range,allRanges]
                        constructor <;> constructor <;> linarith [hc.1,hc.2,hu.1,hu.2]
                      ·
                        refine ⟨⟨20,by decide⟩,?_⟩
                        norm_num [WithinLeaf,range,allRanges]
                        constructor <;> constructor <;> linarith [hc.1,hc.2,hu.1,hu.2]
                    ·
                      refine ⟨⟨21,by decide⟩,?_⟩
                      norm_num [WithinLeaf,range,allRanges]
                      constructor <;> constructor <;> linarith [hc.1,hc.2,hu.1,hu.2]
        ·
          by_cases h4 : u ≤ (((-1) / 4):ℝ)
          ·
            refine ⟨⟨22,by decide⟩,?_⟩
            norm_num [WithinLeaf,range,allRanges]
            constructor <;> constructor <;> linarith [hc.1,hc.2,hu.1,hu.2]
          ·
            by_cases h5 : c ≤ (((-1) / 8):ℝ)
            ·
              refine ⟨⟨23,by decide⟩,?_⟩
              norm_num [WithinLeaf,range,allRanges]
              constructor <;> constructor <;> linarith [hc.1,hc.2,hu.1,hu.2]
            ·
              refine ⟨⟨24,by decide⟩,?_⟩
              norm_num [WithinLeaf,range,allRanges]
              constructor <;> constructor <;> linarith [hc.1,hc.2,hu.1,hu.2]
  ·
    by_cases h1 : c ≤ (((-1) / 2):ℝ)
    ·
      by_cases h2 : u ≤ ((1 / 2):ℝ)
      ·
        by_cases h3 : c ≤ (((-3) / 4):ℝ)
        ·
          by_cases h4 : u ≤ ((1 / 4):ℝ)
          ·
            refine ⟨⟨25,by decide⟩,?_⟩
            norm_num [WithinLeaf,range,allRanges]
            constructor <;> constructor <;> linarith [hc.1,hc.2,hu.1,hu.2]
          ·
            refine ⟨⟨26,by decide⟩,?_⟩
            norm_num [WithinLeaf,range,allRanges]
            constructor <;> constructor <;> linarith [hc.1,hc.2,hu.1,hu.2]
        ·
          by_cases h4 : u ≤ ((1 / 4):ℝ)
          ·
            by_cases h5 : c ≤ (((-5) / 8):ℝ)
            ·
              refine ⟨⟨27,by decide⟩,?_⟩
              norm_num [WithinLeaf,range,allRanges]
              constructor <;> constructor <;> linarith [hc.1,hc.2,hu.1,hu.2]
            ·
              by_cases h6 : u ≤ ((1 / 8):ℝ)
              ·
                refine ⟨⟨28,by decide⟩,?_⟩
                norm_num [WithinLeaf,range,allRanges]
                constructor <;> constructor <;> linarith [hc.1,hc.2,hu.1,hu.2]
              ·
                refine ⟨⟨29,by decide⟩,?_⟩
                norm_num [WithinLeaf,range,allRanges]
                constructor <;> constructor <;> linarith [hc.1,hc.2,hu.1,hu.2]
          ·
            refine ⟨⟨30,by decide⟩,?_⟩
            norm_num [WithinLeaf,range,allRanges]
            constructor <;> constructor <;> linarith [hc.1,hc.2,hu.1,hu.2]
      ·
        refine ⟨⟨31,by decide⟩,?_⟩
        norm_num [WithinLeaf,range,allRanges]
        constructor <;> constructor <;> linarith [hc.1,hc.2,hu.1,hu.2]
    ·
      by_cases h2 : u ≤ ((1 / 2):ℝ)
      ·
        by_cases h3 : c ≤ (((-1) / 4):ℝ)
        ·
          by_cases h4 : u ≤ ((1 / 4):ℝ)
          ·
            by_cases h5 : c ≤ (((-3) / 8):ℝ)
            ·
              by_cases h6 : u ≤ ((1 / 8):ℝ)
              ·
                by_cases h7 : c ≤ (((-7) / 16):ℝ)
                ·
                  refine ⟨⟨32,by decide⟩,?_⟩
                  norm_num [WithinLeaf,range,allRanges]
                  constructor <;> constructor <;> linarith [hc.1,hc.2,hu.1,hu.2]
                ·
                  by_cases h8 : u ≤ ((1 / 16):ℝ)
                  ·
                    by_cases h9 : c ≤ (((-13) / 32):ℝ)
                    ·
                      refine ⟨⟨33,by decide⟩,?_⟩
                      norm_num [WithinLeaf,range,allRanges]
                      constructor <;> constructor <;> linarith [hc.1,hc.2,hu.1,hu.2]
                    ·
                      refine ⟨⟨34,by decide⟩,?_⟩
                      norm_num [WithinLeaf,range,allRanges]
                      constructor <;> constructor <;> linarith [hc.1,hc.2,hu.1,hu.2]
                  ·
                    refine ⟨⟨35,by decide⟩,?_⟩
                    norm_num [WithinLeaf,range,allRanges]
                    constructor <;> constructor <;> linarith [hc.1,hc.2,hu.1,hu.2]
              ·
                refine ⟨⟨36,by decide⟩,?_⟩
                norm_num [WithinLeaf,range,allRanges]
                constructor <;> constructor <;> linarith [hc.1,hc.2,hu.1,hu.2]
            ·
              by_cases h6 : u ≤ ((1 / 8):ℝ)
              ·
                by_cases h7 : c ≤ (((-5) / 16):ℝ)
                ·
                  by_cases h8 : u ≤ ((1 / 16):ℝ)
                  ·
                    by_cases h9 : c ≤ (((-11) / 32):ℝ)
                    ·
                      by_cases h10 : u ≤ ((1 / 32):ℝ)
                      ·
                        by_cases h11 : c ≤ (((-23) / 64):ℝ)
                        ·
                          refine ⟨⟨37,by decide⟩,?_⟩
                          norm_num [WithinLeaf,range,allRanges]
                          constructor <;> constructor <;> linarith [hc.1,hc.2,hu.1,hu.2]
                        ·
                          by_cases h12 : u ≤ ((1 / 64):ℝ)
                          ·
                            refine ⟨⟨38,by decide⟩,?_⟩
                            norm_num [WithinLeaf,range,allRanges]
                            constructor <;> constructor <;> linarith [hc.1,hc.2,hu.1,hu.2]
                          ·
                            refine ⟨⟨39,by decide⟩,?_⟩
                            norm_num [WithinLeaf,range,allRanges]
                            constructor <;> constructor <;> linarith [hc.1,hc.2,hu.1,hu.2]
                      ·
                        by_cases h11 : c ≤ (((-23) / 64):ℝ)
                        ·
                          refine ⟨⟨40,by decide⟩,?_⟩
                          norm_num [WithinLeaf,range,allRanges]
                          constructor <;> constructor <;> linarith [hc.1,hc.2,hu.1,hu.2]
                        ·
                          by_cases h12 : u ≤ ((3 / 64):ℝ)
                          ·
                            by_cases h13 : c ≤ (((-45) / 128):ℝ)
                            ·
                              refine ⟨⟨41,by decide⟩,?_⟩
                              norm_num [WithinLeaf,range,allRanges]
                              constructor <;> constructor <;> linarith [hc.1,hc.2,hu.1,hu.2]
                            ·
                              by_cases h14 : u ≤ ((5 / 128):ℝ)
                              ·
                                refine ⟨⟨42,by decide⟩,?_⟩
                                norm_num [WithinLeaf,range,allRanges]
                                constructor <;> constructor <;> linarith [hc.1,hc.2,hu.1,hu.2]
                              ·
                                refine ⟨⟨43,by decide⟩,?_⟩
                                norm_num [WithinLeaf,range,allRanges]
                                constructor <;> constructor <;> linarith [hc.1,hc.2,hu.1,hu.2]
                          ·
                            refine ⟨⟨44,by decide⟩,?_⟩
                            norm_num [WithinLeaf,range,allRanges]
                            constructor <;> constructor <;> linarith [hc.1,hc.2,hu.1,hu.2]
                    ·
                      by_cases h10 : u ≤ ((1 / 32):ℝ)
                      ·
                        by_cases h11 : c ≤ (((-21) / 64):ℝ)
                        ·
                          by_cases h12 : u ≤ ((1 / 64):ℝ)
                          ·
                            refine ⟨⟨45,by decide⟩,?_⟩
                            norm_num [WithinLeaf,range,allRanges]
                            constructor <;> constructor <;> linarith [hc.1,hc.2,hu.1,hu.2]
                          ·
                            by_cases h13 : c ≤ (((-43) / 128):ℝ)
                            ·
                              refine ⟨⟨46,by decide⟩,?_⟩
                              norm_num [WithinLeaf,range,allRanges]
                              constructor <;> constructor <;> linarith [hc.1,hc.2,hu.1,hu.2]
                            ·
                              by_cases h14 : u ≤ ((3 / 128):ℝ)
                              ·
                                refine ⟨⟨47,by decide⟩,?_⟩
                                norm_num [WithinLeaf,range,allRanges]
                                constructor <;> constructor <;> linarith [hc.1,hc.2,hu.1,hu.2]
                              ·
                                refine ⟨⟨48,by decide⟩,?_⟩
                                norm_num [WithinLeaf,range,allRanges]
                                constructor <;> constructor <;> linarith [hc.1,hc.2,hu.1,hu.2]
                        ·
                          by_cases h12 : u ≤ ((1 / 64):ℝ)
                          ·
                            refine ⟨⟨49,by decide⟩,?_⟩
                            norm_num [WithinLeaf,range,allRanges]
                            constructor <;> constructor <;> linarith [hc.1,hc.2,hu.1,hu.2]
                          ·
                            refine ⟨⟨50,by decide⟩,?_⟩
                            norm_num [WithinLeaf,range,allRanges]
                            constructor <;> constructor <;> linarith [hc.1,hc.2,hu.1,hu.2]
                      ·
                        by_cases h11 : c ≤ (((-21) / 64):ℝ)
                        ·
                          by_cases h12 : u ≤ ((3 / 64):ℝ)
                          ·
                            by_cases h13 : c ≤ (((-43) / 128):ℝ)
                            ·
                              by_cases h14 : u ≤ ((5 / 128):ℝ)
                              ·
                                refine ⟨⟨51,by decide⟩,?_⟩
                                norm_num [WithinLeaf,range,allRanges]
                                constructor <;> constructor <;> linarith [hc.1,hc.2,hu.1,hu.2]
                              ·
                                by_cases h15 : c ≤ (((-87) / 256):ℝ)
                                ·
                                  refine ⟨⟨52,by decide⟩,?_⟩
                                  norm_num [WithinLeaf,range,allRanges]
                                  constructor <;> constructor <;> linarith [hc.1,hc.2,hu.1,hu.2]
                                ·
                                  by_cases h16 : u ≤ ((11 / 256):ℝ)
                                  ·
                                    refine ⟨⟨53,by decide⟩,?_⟩
                                    norm_num [WithinLeaf,range,allRanges]
                                    constructor <;> constructor <;> linarith [hc.1,hc.2,hu.1,hu.2]
                                  ·
                                    refine ⟨⟨54,by decide⟩,?_⟩
                                    norm_num [WithinLeaf,range,allRanges]
                                    constructor <;> constructor <;> linarith [hc.1,hc.2,hu.1,hu.2]
                            ·
                              by_cases h14 : u ≤ ((5 / 128):ℝ)
                              ·
                                by_cases h15 : c ≤ (((-85) / 256):ℝ)
                                ·
                                  by_cases h16 : u ≤ ((9 / 256):ℝ)
                                  ·
                                    refine ⟨⟨55,by decide⟩,?_⟩
                                    norm_num [WithinLeaf,range,allRanges]
                                    constructor <;> constructor <;> linarith [hc.1,hc.2,hu.1,hu.2]
                                  ·
                                    refine ⟨⟨56,by decide⟩,?_⟩
                                    norm_num [WithinLeaf,range,allRanges]
                                    constructor <;> constructor <;> linarith [hc.1,hc.2,hu.1,hu.2]
                                ·
                                  refine ⟨⟨57,by decide⟩,?_⟩
                                  norm_num [WithinLeaf,range,allRanges]
                                  constructor <;> constructor <;> linarith [hc.1,hc.2,hu.1,hu.2]
                              ·
                                by_cases h15 : c ≤ (((-85) / 256):ℝ)
                                ·
                                  by_cases h16 : u ≤ ((11 / 256):ℝ)
                                  ·
                                    by_cases h17 : c ≤ (((-171) / 512):ℝ)
                                    ·
                                      refine ⟨⟨58,by decide⟩,?_⟩
                                      norm_num [WithinLeaf,range,allRanges]
                                      constructor <;> constructor <;> linarith [hc.1,hc.2,hu.1,hu.2]
                                    ·
                                      refine ⟨⟨59,by decide⟩,?_⟩
                                      norm_num [WithinLeaf,range,allRanges]
                                      constructor <;> constructor <;> linarith [hc.1,hc.2,hu.1,hu.2]
                                  ·
                                    by_cases h17 : c ≤ (((-171) / 512):ℝ)
                                    ·
                                      by_cases h18 : u ≤ ((23 / 512):ℝ)
                                      ·
                                        refine ⟨⟨60,by decide⟩,?_⟩
                                        norm_num [WithinLeaf,range,allRanges]
                                        constructor <;> constructor <;> linarith [hc.1,hc.2,hu.1,hu.2]
                                      ·
                                        refine ⟨⟨61,by decide⟩,?_⟩
                                        norm_num [WithinLeaf,range,allRanges]
                                        constructor <;> constructor <;> linarith [hc.1,hc.2,hu.1,hu.2]
                                    ·
                                      refine ⟨⟨62,by decide⟩,?_⟩
                                      norm_num [WithinLeaf,range,allRanges]
                                      constructor <;> constructor <;> linarith [hc.1,hc.2,hu.1,hu.2]
                                ·
                                  refine ⟨⟨63,by decide⟩,?_⟩
                                  norm_num [WithinLeaf,range,allRanges]
                                  constructor <;> constructor <;> linarith [hc.1,hc.2,hu.1,hu.2]
                          ·
                            by_cases h13 : c ≤ (((-43) / 128):ℝ)
                            ·
                              by_cases h14 : u ≤ ((7 / 128):ℝ)
                              ·
                                by_cases h15 : c ≤ (((-87) / 256):ℝ)
                                ·
                                  refine ⟨⟨64,by decide⟩,?_⟩
                                  norm_num [WithinLeaf,range,allRanges]
                                  constructor <;> constructor <;> linarith [hc.1,hc.2,hu.1,hu.2]
                                ·
                                  by_cases h16 : u ≤ ((13 / 256):ℝ)
                                  ·
                                    refine ⟨⟨65,by decide⟩,?_⟩
                                    norm_num [WithinLeaf,range,allRanges]
                                    constructor <;> constructor <;> linarith [hc.1,hc.2,hu.1,hu.2]
                                  ·
                                    refine ⟨⟨66,by decide⟩,?_⟩
                                    norm_num [WithinLeaf,range,allRanges]
                                    constructor <;> constructor <;> linarith [hc.1,hc.2,hu.1,hu.2]
                              ·
                                refine ⟨⟨67,by decide⟩,?_⟩
                                norm_num [WithinLeaf,range,allRanges]
                                constructor <;> constructor <;> linarith [hc.1,hc.2,hu.1,hu.2]
                            ·
                              refine ⟨⟨68,by decide⟩,?_⟩
                              norm_num [WithinLeaf,range,allRanges]
                              constructor <;> constructor <;> linarith [hc.1,hc.2,hu.1,hu.2]
                        ·
                          refine ⟨⟨69,by decide⟩,?_⟩
                          norm_num [WithinLeaf,range,allRanges]
                          constructor <;> constructor <;> linarith [hc.1,hc.2,hu.1,hu.2]
                  ·
                    by_cases h9 : c ≤ (((-11) / 32):ℝ)
                    ·
                      refine ⟨⟨70,by decide⟩,?_⟩
                      norm_num [WithinLeaf,range,allRanges]
                      constructor <;> constructor <;> linarith [hc.1,hc.2,hu.1,hu.2]
                    ·
                      by_cases h10 : u ≤ ((3 / 32):ℝ)
                      ·
                        by_cases h11 : c ≤ (((-21) / 64):ℝ)
                        ·
                          refine ⟨⟨71,by decide⟩,?_⟩
                          norm_num [WithinLeaf,range,allRanges]
                          constructor <;> constructor <;> linarith [hc.1,hc.2,hu.1,hu.2]
                        ·
                          refine ⟨⟨72,by decide⟩,?_⟩
                          norm_num [WithinLeaf,range,allRanges]
                          constructor <;> constructor <;> linarith [hc.1,hc.2,hu.1,hu.2]
                      ·
                        refine ⟨⟨73,by decide⟩,?_⟩
                        norm_num [WithinLeaf,range,allRanges]
                        constructor <;> constructor <;> linarith [hc.1,hc.2,hu.1,hu.2]
                ·
                  refine ⟨⟨74,by decide⟩,?_⟩
                  norm_num [WithinLeaf,range,allRanges]
                  constructor <;> constructor <;> linarith [hc.1,hc.2,hu.1,hu.2]
              ·
                by_cases h7 : c ≤ (((-5) / 16):ℝ)
                ·
                  refine ⟨⟨75,by decide⟩,?_⟩
                  norm_num [WithinLeaf,range,allRanges]
                  constructor <;> constructor <;> linarith [hc.1,hc.2,hu.1,hu.2]
                ·
                  refine ⟨⟨76,by decide⟩,?_⟩
                  norm_num [WithinLeaf,range,allRanges]
                  constructor <;> constructor <;> linarith [hc.1,hc.2,hu.1,hu.2]
          ·
            refine ⟨⟨77,by decide⟩,?_⟩
            norm_num [WithinLeaf,range,allRanges]
            constructor <;> constructor <;> linarith [hc.1,hc.2,hu.1,hu.2]
        ·
          refine ⟨⟨78,by decide⟩,?_⟩
          norm_num [WithinLeaf,range,allRanges]
          constructor <;> constructor <;> linarith [hc.1,hc.2,hu.1,hu.2]
      ·
        refine ⟨⟨79,by decide⟩,?_⟩
        norm_num [WithinLeaf,range,allRanges]
        constructor <;> constructor <;> linarith [hc.1,hc.2,hu.1,hu.2]

end Erdos513.Certificates.PlateauP

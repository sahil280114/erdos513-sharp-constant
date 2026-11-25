import Erdos513.Certificates.IntervalAnnotatedDAG

/-! Generated from the exact spectral graph and proposed interval witnesses.
Generator: scripts/certificates/emit_spectral_lean.py.  The generator is not
trusted; all finite acceptance claims below are checked by the Lean kernel.
The graph's connection with the manuscript's spectral formulas and analytic
tail quantities is a separate formalization obligation. -/

set_option maxRecDepth 300000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Erdos513.Certificates.Spectral
open Erdos513.Certificates.IntervalKernel


def graphTable : Annotated.Table (Option Instr) :=
  (.branch 1025
    (.branch 512
      (.branch 256
        (.branch 128
          (.branch 64
            (.branch 32
              (.branch 16
                (.branch 8
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.input 0))))
                        (.leaf ((some (.input 1)))))
                      (.branch 1
                        (.leaf ((some (.input 2))))
                        (.leaf ((some (.input 3))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.integer 1))))
                        (.leaf ((some (.integer 0)))))
                      (.branch 1
                        (.leaf ((some (.pow 1 2))))
                        (.leaf ((some (.neg 4)))))))
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 6 7))))
                        (.leaf ((some (.add 6 4)))))
                      (.branch 1
                        (.leaf ((some (.inv 9 0))))
                        (.leaf ((some (.mul 8 10))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.integer 2))))
                        (.leaf ((some (.mul 1 12)))))
                      (.branch 1
                        (.leaf ((some (.mul 13 10))))
                        (.leaf ((some (.mul 11 0))))))))
                (.branch 8
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 14 5))))
                        (.leaf ((some (.neg 16)))))
                      (.branch 1
                        (.leaf ((some (.add 15 17))))
                        (.leaf ((some (.mul 11 5))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 14 0))))
                        (.leaf ((some (.add 19 20)))))
                      (.branch 1
                        (.leaf ((some (.mul 4 18))))
                        (.leaf ((some (.mul 5 21)))))))
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.neg 23))))
                        (.leaf ((some (.add 22 24)))))
                      (.branch 1
                        (.leaf ((some (.mul 4 21))))
                        (.leaf ((some (.mul 5 18))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 26 27))))
                        (.leaf ((some (.mul 25 18)))))
                      (.branch 1
                        (.leaf ((some (.mul 28 21))))
                        (.leaf ((some (.neg 30)))))))))
              (.branch 16
                (.branch 8
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 29 31))))
                        (.leaf ((some (.mul 25 21)))))
                      (.branch 1
                        (.leaf ((some (.mul 28 18))))
                        (.leaf ((some (.add 33 34))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 32 18))))
                        (.leaf ((some (.mul 35 21)))))
                      (.branch 1
                        (.leaf ((some (.neg 37))))
                        (.leaf ((some (.add 36 38)))))))
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 32 21))))
                        (.leaf ((some (.mul 35 18)))))
                      (.branch 1
                        (.leaf ((some (.add 40 41))))
                        (.leaf ((some (.mul 39 18))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 42 21))))
                        (.leaf ((some (.neg 44)))))
                      (.branch 1
                        (.leaf ((some (.add 43 45))))
                        (.leaf ((some (.mul 39 21))))))))
                (.branch 8
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 42 18))))
                        (.leaf ((some (.add 47 48)))))
                      (.branch 1
                        (.leaf ((some (.mul 46 18))))
                        (.leaf ((some (.mul 49 21))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.neg 51))))
                        (.leaf ((some (.add 50 52)))))
                      (.branch 1
                        (.leaf ((some (.mul 46 21))))
                        (.leaf ((some (.mul 49 18)))))))
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 54 55))))
                        (.leaf ((some (.mul 53 18)))))
                      (.branch 1
                        (.leaf ((some (.mul 56 21))))
                        (.leaf ((some (.neg 58))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 57 59))))
                        (.leaf ((some (.mul 53 21)))))
                      (.branch 1
                        (.leaf ((some (.mul 56 18))))
                        (.leaf ((some (.add 61 62))))))))))
            (.branch 32
              (.branch 16
                (.branch 8
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 60 18))))
                        (.leaf ((some (.mul 63 21)))))
                      (.branch 1
                        (.leaf ((some (.neg 65))))
                        (.leaf ((some (.add 64 66))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 60 21))))
                        (.leaf ((some (.mul 63 18)))))
                      (.branch 1
                        (.leaf ((some (.add 68 69))))
                        (.leaf ((some (.mul 67 18)))))))
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 70 21))))
                        (.leaf ((some (.neg 72)))))
                      (.branch 1
                        (.leaf ((some (.add 71 73))))
                        (.leaf ((some (.mul 67 21))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 70 18))))
                        (.leaf ((some (.add 75 76)))))
                      (.branch 1
                        (.leaf ((some (.mul 74 18))))
                        (.leaf ((some (.mul 77 21))))))))
                (.branch 8
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.neg 79))))
                        (.leaf ((some (.add 78 80)))))
                      (.branch 1
                        (.leaf ((some (.mul 74 21))))
                        (.leaf ((some (.mul 77 18))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 82 83))))
                        (.leaf ((some (.mul 81 18)))))
                      (.branch 1
                        (.leaf ((some (.mul 84 21))))
                        (.leaf ((some (.neg 86)))))))
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 85 87))))
                        (.leaf ((some (.mul 81 21)))))
                      (.branch 1
                        (.leaf ((some (.mul 84 18))))
                        (.leaf ((some (.add 89 90))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 88 18))))
                        (.leaf ((some (.mul 91 21)))))
                      (.branch 1
                        (.leaf ((some (.neg 93))))
                        (.leaf ((some (.add 92 94)))))))))
              (.branch 16
                (.branch 8
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 88 21))))
                        (.leaf ((some (.mul 91 18)))))
                      (.branch 1
                        (.leaf ((some (.add 96 97))))
                        (.leaf ((some (.mul 95 18))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 98 21))))
                        (.leaf ((some (.neg 100)))))
                      (.branch 1
                        (.leaf ((some (.add 99 101))))
                        (.leaf ((some (.mul 95 21)))))))
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 98 18))))
                        (.leaf ((some (.add 103 104)))))
                      (.branch 1
                        (.leaf ((some (.mul 102 18))))
                        (.leaf ((some (.mul 105 21))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.neg 107))))
                        (.leaf ((some (.add 106 108)))))
                      (.branch 1
                        (.leaf ((some (.mul 102 21))))
                        (.leaf ((some (.mul 105 18))))))))
                (.branch 8
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 110 111))))
                        (.leaf ((some (.mul 109 18)))))
                      (.branch 1
                        (.leaf ((some (.mul 112 21))))
                        (.leaf ((some (.neg 114))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 113 115))))
                        (.leaf ((some (.mul 109 21)))))
                      (.branch 1
                        (.leaf ((some (.mul 112 18))))
                        (.leaf ((some (.add 117 118)))))))
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 116 18))))
                        (.leaf ((some (.mul 119 21)))))
                      (.branch 1
                        (.leaf ((some (.neg 121))))
                        (.leaf ((some (.add 120 122))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 116 21))))
                        (.leaf ((some (.mul 119 18)))))
                      (.branch 1
                        (.leaf ((some (.add 124 125))))
                        (.leaf ((some (.mul 123 18)))))))))))
          (.branch 64
            (.branch 32
              (.branch 16
                (.branch 8
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 126 21))))
                        (.leaf ((some (.neg 128)))))
                      (.branch 1
                        (.leaf ((some (.add 127 129))))
                        (.leaf ((some (.mul 123 21))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 126 18))))
                        (.leaf ((some (.add 131 132)))))
                      (.branch 1
                        (.leaf ((some (.mul 130 18))))
                        (.leaf ((some (.mul 133 21)))))))
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.neg 135))))
                        (.leaf ((some (.add 134 136)))))
                      (.branch 1
                        (.leaf ((some (.mul 130 21))))
                        (.leaf ((some (.mul 133 18))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 138 139))))
                        (.leaf ((some (.mul 137 18)))))
                      (.branch 1
                        (.leaf ((some (.mul 140 21))))
                        (.leaf ((some (.neg 142))))))))
                (.branch 8
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 141 143))))
                        (.leaf ((some (.mul 137 21)))))
                      (.branch 1
                        (.leaf ((some (.mul 140 18))))
                        (.leaf ((some (.add 145 146))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 144 18))))
                        (.leaf ((some (.mul 147 21)))))
                      (.branch 1
                        (.leaf ((some (.neg 149))))
                        (.leaf ((some (.add 148 150)))))))
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 144 21))))
                        (.leaf ((some (.mul 147 18)))))
                      (.branch 1
                        (.leaf ((some (.add 152 153))))
                        (.leaf ((some (.mul 151 18))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 154 21))))
                        (.leaf ((some (.neg 156)))))
                      (.branch 1
                        (.leaf ((some (.add 155 157))))
                        (.leaf ((some (.mul 151 21)))))))))
              (.branch 16
                (.branch 8
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 154 18))))
                        (.leaf ((some (.add 159 160)))))
                      (.branch 1
                        (.leaf ((some (.mul 158 18))))
                        (.leaf ((some (.mul 161 21))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.neg 163))))
                        (.leaf ((some (.add 162 164)))))
                      (.branch 1
                        (.leaf ((some (.mul 158 21))))
                        (.leaf ((some (.mul 161 18)))))))
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 166 167))))
                        (.leaf ((some (.mul 165 18)))))
                      (.branch 1
                        (.leaf ((some (.mul 168 21))))
                        (.leaf ((some (.neg 170))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 169 171))))
                        (.leaf ((some (.mul 165 21)))))
                      (.branch 1
                        (.leaf ((some (.mul 168 18))))
                        (.leaf ((some (.add 173 174))))))))
                (.branch 8
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 172 18))))
                        (.leaf ((some (.mul 175 21)))))
                      (.branch 1
                        (.leaf ((some (.neg 177))))
                        (.leaf ((some (.add 176 178))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 172 21))))
                        (.leaf ((some (.mul 175 18)))))
                      (.branch 1
                        (.leaf ((some (.add 180 181))))
                        (.leaf ((some (.mul 179 18)))))))
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 182 21))))
                        (.leaf ((some (.neg 184)))))
                      (.branch 1
                        (.leaf ((some (.add 183 185))))
                        (.leaf ((some (.mul 179 21))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 182 18))))
                        (.leaf ((some (.add 187 188)))))
                      (.branch 1
                        (.leaf ((some (.mul 186 18))))
                        (.leaf ((some (.mul 189 21))))))))))
            (.branch 32
              (.branch 16
                (.branch 8
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.neg 191))))
                        (.leaf ((some (.add 190 192)))))
                      (.branch 1
                        (.leaf ((some (.mul 186 21))))
                        (.leaf ((some (.mul 189 18))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 194 195))))
                        (.leaf ((some (.mul 193 18)))))
                      (.branch 1
                        (.leaf ((some (.mul 196 21))))
                        (.leaf ((some (.neg 198)))))))
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 197 199))))
                        (.leaf ((some (.mul 193 21)))))
                      (.branch 1
                        (.leaf ((some (.mul 196 18))))
                        (.leaf ((some (.add 201 202))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 200 18))))
                        (.leaf ((some (.mul 203 21)))))
                      (.branch 1
                        (.leaf ((some (.neg 205))))
                        (.leaf ((some (.add 204 206))))))))
                (.branch 8
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 200 21))))
                        (.leaf ((some (.mul 203 18)))))
                      (.branch 1
                        (.leaf ((some (.add 208 209))))
                        (.leaf ((some (.mul 207 18))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 210 21))))
                        (.leaf ((some (.neg 212)))))
                      (.branch 1
                        (.leaf ((some (.add 211 213))))
                        (.leaf ((some (.mul 207 21)))))))
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 210 18))))
                        (.leaf ((some (.add 215 216)))))
                      (.branch 1
                        (.leaf ((some (.mul 214 18))))
                        (.leaf ((some (.mul 217 21))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.neg 219))))
                        (.leaf ((some (.add 218 220)))))
                      (.branch 1
                        (.leaf ((some (.mul 214 21))))
                        (.leaf ((some (.mul 217 18)))))))))
              (.branch 16
                (.branch 8
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 222 223))))
                        (.leaf ((some (.mul 221 18)))))
                      (.branch 1
                        (.leaf ((some (.mul 224 21))))
                        (.leaf ((some (.neg 226))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 225 227))))
                        (.leaf ((some (.mul 221 21)))))
                      (.branch 1
                        (.leaf ((some (.mul 224 18))))
                        (.leaf ((some (.add 229 230)))))))
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 228 18))))
                        (.leaf ((some (.mul 231 21)))))
                      (.branch 1
                        (.leaf ((some (.neg 233))))
                        (.leaf ((some (.add 232 234))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 228 21))))
                        (.leaf ((some (.mul 231 18)))))
                      (.branch 1
                        (.leaf ((some (.add 236 237))))
                        (.leaf ((some (.mul 235 18))))))))
                (.branch 8
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 238 21))))
                        (.leaf ((some (.neg 240)))))
                      (.branch 1
                        (.leaf ((some (.add 239 241))))
                        (.leaf ((some (.mul 235 21))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 238 18))))
                        (.leaf ((some (.add 243 244)))))
                      (.branch 1
                        (.leaf ((some (.mul 242 18))))
                        (.leaf ((some (.mul 245 21)))))))
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.neg 247))))
                        (.leaf ((some (.add 246 248)))))
                      (.branch 1
                        (.leaf ((some (.mul 242 21))))
                        (.leaf ((some (.mul 245 18))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 250 251))))
                        (.leaf ((some (.mul 249 18)))))
                      (.branch 1
                        (.leaf ((some (.mul 252 21))))
                        (.leaf ((some (.neg 254))))))))))))
        (.branch 128
          (.branch 64
            (.branch 32
              (.branch 16
                (.branch 8
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 253 255))))
                        (.leaf ((some (.mul 249 21)))))
                      (.branch 1
                        (.leaf ((some (.mul 252 18))))
                        (.leaf ((some (.add 257 258))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 256 18))))
                        (.leaf ((some (.mul 259 21)))))
                      (.branch 1
                        (.leaf ((some (.neg 261))))
                        (.leaf ((some (.add 260 262)))))))
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 256 21))))
                        (.leaf ((some (.mul 259 18)))))
                      (.branch 1
                        (.leaf ((some (.add 264 265))))
                        (.leaf ((some (.mul 263 18))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 266 21))))
                        (.leaf ((some (.neg 268)))))
                      (.branch 1
                        (.leaf ((some (.add 267 269))))
                        (.leaf ((some (.mul 263 21))))))))
                (.branch 8
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 266 18))))
                        (.leaf ((some (.add 271 272)))))
                      (.branch 1
                        (.leaf ((some (.integer 4))))
                        (.leaf ((some (.mul 4 274))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.integer 3))))
                        (.leaf ((some (.neg 276)))))
                      (.branch 1
                        (.leaf ((some (.add 275 277))))
                        (.leaf ((some (.add 275 7)))))))
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.neg 12))))
                        (.leaf ((some (.add 275 280)))))
                      (.branch 1
                        (.leaf ((some (.mul 281 278))))
                        (.leaf ((some (.add 282 7))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 281 279))))
                        (.leaf ((some (.add 284 7)))))
                      (.branch 1
                        (.leaf ((some (.mul 281 283))))
                        (.leaf ((some (.neg 278)))))))))
              (.branch 16
                (.branch 8
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 286 287))))
                        (.leaf ((some (.mul 281 285)))))
                      (.branch 1
                        (.leaf ((some (.neg 279))))
                        (.leaf ((some (.add 289 290))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 281 288))))
                        (.leaf ((some (.neg 283)))))
                      (.branch 1
                        (.leaf ((some (.add 292 293))))
                        (.leaf ((some (.mul 281 291)))))))
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.neg 285))))
                        (.leaf ((some (.add 295 296)))))
                      (.branch 1
                        (.leaf ((some (.mul 281 294))))
                        (.leaf ((some (.neg 288))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 298 299))))
                        (.leaf ((some (.mul 281 297)))))
                      (.branch 1
                        (.leaf ((some (.neg 291))))
                        (.leaf ((some (.add 301 302))))))))
                (.branch 8
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 281 300))))
                        (.leaf ((some (.neg 294)))))
                      (.branch 1
                        (.leaf ((some (.add 304 305))))
                        (.leaf ((some (.mul 281 303))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.neg 297))))
                        (.leaf ((some (.add 307 308)))))
                      (.branch 1
                        (.leaf ((some (.mul 281 306))))
                        (.leaf ((some (.neg 300)))))))
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 310 311))))
                        (.leaf ((some (.mul 281 309)))))
                      (.branch 1
                        (.leaf ((some (.neg 303))))
                        (.leaf ((some (.add 313 314))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 281 312))))
                        (.leaf ((some (.neg 306)))))
                      (.branch 1
                        (.leaf ((some (.add 316 317))))
                        (.leaf ((some (.mul 281 315))))))))))
            (.branch 32
              (.branch 16
                (.branch 8
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.neg 309))))
                        (.leaf ((some (.add 319 320)))))
                      (.branch 1
                        (.leaf ((some (.sqrt 4 1))))
                        (.leaf ((some (.add 4 7))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.sqrt 323 2))))
                        (.leaf ((some (.mul 322 4)))))
                      (.branch 1
                        (.leaf ((some (.mul 322 278))))
                        (.leaf ((some (.mul 322 283)))))))
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 322 288))))
                        (.leaf ((some (.mul 322 294)))))
                      (.branch 1
                        (.leaf ((some (.mul 322 300))))
                        (.leaf ((some (.mul 322 306))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 322 312))))
                        (.leaf ((some (.mul 322 318)))))
                      (.branch 1
                        (.leaf ((some (.mul 324 4))))
                        (.leaf ((some (.mul 324 279))))))))
                (.branch 8
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 324 285))))
                        (.leaf ((some (.mul 324 291)))))
                      (.branch 1
                        (.leaf ((some (.mul 324 297))))
                        (.leaf ((some (.mul 324 303))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 324 309))))
                        (.leaf ((some (.mul 324 315)))))
                      (.branch 1
                        (.leaf ((some (.mul 324 321))))
                        (.leaf ((some (.mul 325 12)))))))
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 4 343))))
                        (.leaf ((some (.mul 5 5)))))
                      (.branch 1
                        (.leaf ((some (.neg 345))))
                        (.leaf ((some (.add 344 346))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 4 5))))
                        (.leaf ((some (.mul 5 343)))))
                      (.branch 1
                        (.leaf ((some (.add 348 349))))
                        (.leaf ((some (.add 5 347)))))))))
              (.branch 16
                (.branch 8
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 5 350))))
                        (.leaf ((some (.integer (-2))))))
                      (.branch 1
                        (.leaf ((some (.mul 334 353))))
                        (.leaf ((some (.mul 4 354))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 355 346))))
                        (.leaf ((some (.mul 5 354)))))
                      (.branch 1
                        (.leaf ((some (.add 348 357))))
                        (.leaf ((some (.add 5 356)))))))
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 5 358))))
                        (.leaf ((some (.mul 326 12)))))
                      (.branch 1
                        (.leaf ((some (.mul 25 361))))
                        (.leaf ((some (.mul 28 5))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.neg 363))))
                        (.leaf ((some (.add 362 364)))))
                      (.branch 1
                        (.leaf ((some (.mul 25 5))))
                        (.leaf ((some (.mul 28 361))))))))
                (.branch 8
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 366 367))))
                        (.leaf ((some (.add 351 365)))))
                      (.branch 1
                        (.leaf ((some (.add 352 368))))
                        (.leaf ((some (.integer (-6)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 335 371))))
                        (.leaf ((some (.mul 25 372)))))
                      (.branch 1
                        (.leaf ((some (.add 373 364))))
                        (.leaf ((some (.mul 28 372)))))))
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 366 375))))
                        (.leaf ((some (.add 359 374)))))
                      (.branch 1
                        (.leaf ((some (.add 360 376))))
                        (.leaf ((some (.mul 327 12))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 39 379))))
                        (.leaf ((some (.mul 42 5)))))
                      (.branch 1
                        (.leaf ((some (.neg 381))))
                        (.leaf ((some (.add 380 382)))))))))))
          (.branch 64
            (.branch 32
              (.branch 16
                (.branch 8
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 39 5))))
                        (.leaf ((some (.mul 42 379)))))
                      (.branch 1
                        (.leaf ((some (.add 384 385))))
                        (.leaf ((some (.add 369 383))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 370 386))))
                        (.leaf ((some (.integer (-10))))))
                      (.branch 1
                        (.leaf ((some (.mul 336 389))))
                        (.leaf ((some (.mul 39 390)))))))
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 391 382))))
                        (.leaf ((some (.mul 42 390)))))
                      (.branch 1
                        (.leaf ((some (.add 384 393))))
                        (.leaf ((some (.add 377 392))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 378 394))))
                        (.leaf ((some (.mul 328 12)))))
                      (.branch 1
                        (.leaf ((some (.mul 60 397))))
                        (.leaf ((some (.mul 63 5))))))))
                (.branch 8
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.neg 399))))
                        (.leaf ((some (.add 398 400)))))
                      (.branch 1
                        (.leaf ((some (.mul 60 5))))
                        (.leaf ((some (.mul 63 397))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 402 403))))
                        (.leaf ((some (.add 387 401)))))
                      (.branch 1
                        (.leaf ((some (.add 388 404))))
                        (.leaf ((some (.integer (-14))))))))
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 337 407))))
                        (.leaf ((some (.mul 60 408)))))
                      (.branch 1
                        (.leaf ((some (.add 409 400))))
                        (.leaf ((some (.mul 63 408))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 402 411))))
                        (.leaf ((some (.add 395 410)))))
                      (.branch 1
                        (.leaf ((some (.add 396 412))))
                        (.leaf ((some (.mul 329 12)))))))))
              (.branch 16
                (.branch 8
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 88 415))))
                        (.leaf ((some (.mul 91 5)))))
                      (.branch 1
                        (.leaf ((some (.neg 417))))
                        (.leaf ((some (.add 416 418))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 88 5))))
                        (.leaf ((some (.mul 91 415)))))
                      (.branch 1
                        (.leaf ((some (.add 420 421))))
                        (.leaf ((some (.add 405 419)))))))
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 406 422))))
                        (.leaf ((some (.integer (-18))))))
                      (.branch 1
                        (.leaf ((some (.mul 338 425))))
                        (.leaf ((some (.mul 88 426))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 427 418))))
                        (.leaf ((some (.mul 91 426)))))
                      (.branch 1
                        (.leaf ((some (.add 420 429))))
                        (.leaf ((some (.add 413 428))))))))
                (.branch 8
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 414 430))))
                        (.leaf ((some (.mul 330 12)))))
                      (.branch 1
                        (.leaf ((some (.mul 123 433))))
                        (.leaf ((some (.mul 126 5))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.neg 435))))
                        (.leaf ((some (.add 434 436)))))
                      (.branch 1
                        (.leaf ((some (.mul 123 5))))
                        (.leaf ((some (.mul 126 433)))))))
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 438 439))))
                        (.leaf ((some (.add 423 437)))))
                      (.branch 1
                        (.leaf ((some (.add 424 440))))
                        (.leaf ((some (.integer (-22)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 339 443))))
                        (.leaf ((some (.mul 123 444)))))
                      (.branch 1
                        (.leaf ((some (.add 445 436))))
                        (.leaf ((some (.mul 126 444))))))))))
            (.branch 32
              (.branch 16
                (.branch 8
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 438 447))))
                        (.leaf ((some (.add 431 446)))))
                      (.branch 1
                        (.leaf ((some (.add 432 448))))
                        (.leaf ((some (.mul 331 12))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 165 451))))
                        (.leaf ((some (.mul 168 5)))))
                      (.branch 1
                        (.leaf ((some (.neg 453))))
                        (.leaf ((some (.add 452 454)))))))
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 165 5))))
                        (.leaf ((some (.mul 168 451)))))
                      (.branch 1
                        (.leaf ((some (.add 456 457))))
                        (.leaf ((some (.add 441 455))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 442 458))))
                        (.leaf ((some (.integer (-26))))))
                      (.branch 1
                        (.leaf ((some (.mul 340 461))))
                        (.leaf ((some (.mul 165 462))))))))
                (.branch 8
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 463 454))))
                        (.leaf ((some (.mul 168 462)))))
                      (.branch 1
                        (.leaf ((some (.add 456 465))))
                        (.leaf ((some (.add 449 464))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 450 466))))
                        (.leaf ((some (.mul 332 12)))))
                      (.branch 1
                        (.leaf ((some (.mul 214 469))))
                        (.leaf ((some (.mul 217 5)))))))
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.neg 471))))
                        (.leaf ((some (.add 470 472)))))
                      (.branch 1
                        (.leaf ((some (.mul 214 5))))
                        (.leaf ((some (.mul 217 469))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 474 475))))
                        (.leaf ((some (.add 459 473)))))
                      (.branch 1
                        (.leaf ((some (.add 460 476))))
                        (.leaf ((some (.integer (-30))))))))))
              (.branch 16
                (.branch 8
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 341 479))))
                        (.leaf ((some (.mul 214 480)))))
                      (.branch 1
                        (.leaf ((some (.add 481 472))))
                        (.leaf ((some (.mul 217 480))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 474 483))))
                        (.leaf ((some (.add 467 482)))))
                      (.branch 1
                        (.leaf ((some (.add 468 484))))
                        (.leaf ((some (.mul 333 12)))))))
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 270 487))))
                        (.leaf ((some (.mul 273 5)))))
                      (.branch 1
                        (.leaf ((some (.neg 489))))
                        (.leaf ((some (.add 488 490))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 270 5))))
                        (.leaf ((some (.mul 273 487)))))
                      (.branch 1
                        (.leaf ((some (.add 492 493))))
                        (.leaf ((some (.add 477 491))))))))
                (.branch 8
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 478 494))))
                        (.leaf ((some (.integer (-34))))))
                      (.branch 1
                        (.leaf ((some (.mul 342 497))))
                        (.leaf ((some (.mul 270 498))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 499 490))))
                        (.leaf ((some (.mul 273 498)))))
                      (.branch 1
                        (.leaf ((some (.add 492 501))))
                        (.leaf ((some (.add 485 500)))))))
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 486 502))))
                        (.leaf ((some (.input 4)))))
                      (.branch 1
                        (.leaf ((some (.add 495 505))))
                        (.leaf ((some (.input 5))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 496 507))))
                        (.leaf ((some (.input 6)))))
                      (.branch 1
                        (.leaf ((some (.add 503 509))))
                        (.leaf ((some (.input 7)))))))))))))
      (.branch 256
        (.branch 128
          (.branch 64
            (.branch 32
              (.branch 16
                (.branch 8
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 504 511))))
                        (.leaf ((some (.mul 2 12)))))
                      (.branch 1
                        (.leaf ((some (.add 513 7))))
                        (.leaf ((some (.add 513 4))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 513 514))))
                        (.leaf ((some (.add 516 7)))))
                      (.branch 1
                        (.leaf ((some (.mul 513 515))))
                        (.leaf ((some (.add 518 7)))))))
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 513 2))))
                        (.leaf ((some (.add 520 7)))))
                      (.branch 1
                        (.leaf ((some (.mul 513 517))))
                        (.leaf ((some (.neg 514))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 522 523))))
                        (.leaf ((some (.mul 513 519)))))
                      (.branch 1
                        (.leaf ((some (.neg 515))))
                        (.leaf ((some (.add 525 526))))))))
                (.branch 8
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 513 521))))
                        (.leaf ((some (.neg 2)))))
                      (.branch 1
                        (.leaf ((some (.add 528 529))))
                        (.leaf ((some (.mul 513 524))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.neg 517))))
                        (.leaf ((some (.add 531 532)))))
                      (.branch 1
                        (.leaf ((some (.mul 513 527))))
                        (.leaf ((some (.neg 519)))))))
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 534 535))))
                        (.leaf ((some (.mul 513 530)))))
                      (.branch 1
                        (.leaf ((some (.neg 521))))
                        (.leaf ((some (.add 537 538))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 513 533))))
                        (.leaf ((some (.neg 524)))))
                      (.branch 1
                        (.leaf ((some (.add 540 541))))
                        (.leaf ((some (.mul 513 536)))))))))
              (.branch 16
                (.branch 8
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.neg 527))))
                        (.leaf ((some (.add 543 544)))))
                      (.branch 1
                        (.leaf ((some (.mul 513 539))))
                        (.leaf ((some (.neg 530))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 546 547))))
                        (.leaf ((some (.mul 513 542)))))
                      (.branch 1
                        (.leaf ((some (.neg 533))))
                        (.leaf ((some (.add 549 550)))))))
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 513 545))))
                        (.leaf ((some (.neg 536)))))
                      (.branch 1
                        (.leaf ((some (.add 552 553))))
                        (.leaf ((some (.mul 513 548))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.neg 539))))
                        (.leaf ((some (.add 555 556)))))
                      (.branch 1
                        (.leaf ((some (.mul 513 551))))
                        (.leaf ((some (.neg 542))))))))
                (.branch 8
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 558 559))))
                        (.leaf ((some (.mul 513 554)))))
                      (.branch 1
                        (.leaf ((some (.neg 545))))
                        (.leaf ((some (.add 561 562))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 513 557))))
                        (.leaf ((some (.neg 548)))))
                      (.branch 1
                        (.leaf ((some (.add 564 565))))
                        (.leaf ((some (.mul 4 4)))))))
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 567 5))))
                        (.leaf ((some (.mul 361 568)))))
                      (.branch 1
                        (.leaf ((some (.mul 4 569))))
                        (.leaf ((some (.add 570 346))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 5 569))))
                        (.leaf ((some (.add 348 572)))))
                      (.branch 1
                        (.leaf ((some (.add 5 571))))
                        (.leaf ((some (.add 5 573))))))))))
            (.branch 32
              (.branch 16
                (.branch 8
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 335 12))))
                        (.leaf ((some (.mul 576 568)))))
                      (.branch 1
                        (.leaf ((some (.mul 4 577))))
                        (.leaf ((some (.add 578 346))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 5 577))))
                        (.leaf ((some (.add 348 580)))))
                      (.branch 1
                        (.leaf ((some (.add 5 579))))
                        (.leaf ((some (.add 5 581)))))))
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 372 568))))
                        (.leaf ((some (.mul 4 584)))))
                      (.branch 1
                        (.leaf ((some (.add 585 346))))
                        (.leaf ((some (.mul 5 584))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 348 587))))
                        (.leaf ((some (.add 5 586)))))
                      (.branch 1
                        (.leaf ((some (.add 5 588))))
                        (.leaf ((some (.integer 6))))))))
                (.branch 8
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 326 591))))
                        (.leaf ((some (.mul 592 568)))))
                      (.branch 1
                        (.leaf ((some (.mul 4 593))))
                        (.leaf ((some (.add 594 346))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 5 593))))
                        (.leaf ((some (.add 348 596)))))
                      (.branch 1
                        (.leaf ((some (.add 5 595))))
                        (.leaf ((some (.add 5 597)))))))
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 4 12))))
                        (.leaf ((some (.add 600 5)))))
                      (.branch 1
                        (.leaf ((some (.mul 514 4))))
                        (.leaf ((some (.add 601 602))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 515 4))))
                        (.leaf ((some (.add 601 604)))))
                      (.branch 1
                        (.leaf ((some (.mul 379 603))))
                        (.leaf ((some (.mul 32 606)))))))))
              (.branch 16
                (.branch 8
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 35 5))))
                        (.leaf ((some (.neg 608)))))
                      (.branch 1
                        (.leaf ((some (.add 607 609))))
                        (.leaf ((some (.mul 32 5))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 35 606))))
                        (.leaf ((some (.add 611 612)))))
                      (.branch 1
                        (.leaf ((some (.add 574 610))))
                        (.leaf ((some (.add 575 613)))))))
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 336 12))))
                        (.leaf ((some (.mul 616 605)))))
                      (.branch 1
                        (.leaf ((some (.mul 32 617))))
                        (.leaf ((some (.add 618 609))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 35 617))))
                        (.leaf ((some (.add 611 620)))))
                      (.branch 1
                        (.leaf ((some (.add 582 619))))
                        (.leaf ((some (.add 583 621))))))))
                (.branch 8
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 390 603))))
                        (.leaf ((some (.mul 32 624)))))
                      (.branch 1
                        (.leaf ((some (.add 625 609))))
                        (.leaf ((some (.mul 35 624))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 611 627))))
                        (.leaf ((some (.add 589 626)))))
                      (.branch 1
                        (.leaf ((some (.add 590 628))))
                        (.leaf ((some (.integer 10)))))))
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 327 631))))
                        (.leaf ((some (.mul 632 605)))))
                      (.branch 1
                        (.leaf ((some (.mul 32 633))))
                        (.leaf ((some (.add 634 609))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 35 633))))
                        (.leaf ((some (.add 611 636)))))
                      (.branch 1
                        (.leaf ((some (.add 598 635))))
                        (.leaf ((some (.add 599 637)))))))))))
          (.branch 64
            (.branch 32
              (.branch 16
                (.branch 8
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 4 513))))
                        (.leaf ((some (.mul 327 640)))))
                      (.branch 1
                        (.leaf ((some (.mul 25 641))))
                        (.leaf ((some (.add 642 364))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 28 641))))
                        (.leaf ((some (.add 366 644)))))
                      (.branch 1
                        (.leaf ((some (.add 5 643))))
                        (.leaf ((some (.add 5 645)))))))
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 4 276))))
                        (.leaf ((some (.add 648 5)))))
                      (.branch 1
                        (.leaf ((some (.mul 514 12))))
                        (.leaf ((some (.add 649 650))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 517 4))))
                        (.leaf ((some (.add 651 652)))))
                      (.branch 1
                        (.leaf ((some (.mul 515 12))))
                        (.leaf ((some (.add 649 654))))))))
                (.branch 8
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 519 4))))
                        (.leaf ((some (.add 655 656)))))
                      (.branch 1
                        (.leaf ((some (.mul 397 653))))
                        (.leaf ((some (.mul 53 658))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 56 5))))
                        (.leaf ((some (.neg 660)))))
                      (.branch 1
                        (.leaf ((some (.add 659 661))))
                        (.leaf ((some (.mul 53 5)))))))
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 56 658))))
                        (.leaf ((some (.add 663 664)))))
                      (.branch 1
                        (.leaf ((some (.add 614 662))))
                        (.leaf ((some (.add 615 665))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 337 12))))
                        (.leaf ((some (.mul 668 657)))))
                      (.branch 1
                        (.leaf ((some (.mul 53 669))))
                        (.leaf ((some (.add 670 661)))))))))
              (.branch 16
                (.branch 8
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 56 669))))
                        (.leaf ((some (.add 663 672)))))
                      (.branch 1
                        (.leaf ((some (.add 622 671))))
                        (.leaf ((some (.add 623 673))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 408 653))))
                        (.leaf ((some (.mul 53 676)))))
                      (.branch 1
                        (.leaf ((some (.add 677 661))))
                        (.leaf ((some (.mul 56 676)))))))
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 663 679))))
                        (.leaf ((some (.add 629 678)))))
                      (.branch 1
                        (.leaf ((some (.add 630 680))))
                        (.leaf ((some (.integer 14))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 328 683))))
                        (.leaf ((some (.mul 684 657)))))
                      (.branch 1
                        (.leaf ((some (.mul 53 685))))
                        (.leaf ((some (.add 686 661))))))))
                (.branch 8
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 56 685))))
                        (.leaf ((some (.add 663 688)))))
                      (.branch 1
                        (.leaf ((some (.add 638 687))))
                        (.leaf ((some (.add 639 689))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 2 591))))
                        (.leaf ((some (.add 274 692)))))
                      (.branch 1
                        (.leaf ((some (.mul 521 276))))
                        (.leaf ((some (.add 693 694)))))))
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 695 513))))
                        (.leaf ((some (.mul 328 696)))))
                      (.branch 1
                        (.leaf ((some (.mul 46 697))))
                        (.leaf ((some (.mul 49 5))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.neg 699))))
                        (.leaf ((some (.add 698 700)))))
                      (.branch 1
                        (.leaf ((some (.mul 46 5))))
                        (.leaf ((some (.mul 49 697))))))))))
            (.branch 32
              (.branch 16
                (.branch 8
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 702 703))))
                        (.leaf ((some (.add 646 701)))))
                      (.branch 1
                        (.leaf ((some (.add 647 704))))
                        (.leaf ((some (.add 275 5))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 514 276))))
                        (.leaf ((some (.add 707 708)))))
                      (.branch 1
                        (.leaf ((some (.mul 517 12))))
                        (.leaf ((some (.add 709 710)))))))
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 524 4))))
                        (.leaf ((some (.add 711 712)))))
                      (.branch 1
                        (.leaf ((some (.mul 515 276))))
                        (.leaf ((some (.add 707 714))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 519 12))))
                        (.leaf ((some (.add 715 716)))))
                      (.branch 1
                        (.leaf ((some (.mul 527 4))))
                        (.leaf ((some (.add 717 718))))))))
                (.branch 8
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 415 713))))
                        (.leaf ((some (.mul 81 720)))))
                      (.branch 1
                        (.leaf ((some (.mul 84 5))))
                        (.leaf ((some (.neg 722))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 721 723))))
                        (.leaf ((some (.mul 81 5)))))
                      (.branch 1
                        (.leaf ((some (.mul 84 720))))
                        (.leaf ((some (.add 725 726)))))))
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 666 724))))
                        (.leaf ((some (.add 667 727)))))
                      (.branch 1
                        (.leaf ((some (.mul 338 12))))
                        (.leaf ((some (.mul 730 719))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 81 731))))
                        (.leaf ((some (.add 732 723)))))
                      (.branch 1
                        (.leaf ((some (.mul 84 731))))
                        (.leaf ((some (.add 725 734)))))))))
              (.branch 16
                (.branch 8
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 674 733))))
                        (.leaf ((some (.add 675 735)))))
                      (.branch 1
                        (.leaf ((some (.mul 426 713))))
                        (.leaf ((some (.mul 81 738))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 739 723))))
                        (.leaf ((some (.mul 84 738)))))
                      (.branch 1
                        (.leaf ((some (.add 725 741))))
                        (.leaf ((some (.add 681 740)))))))
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 682 742))))
                        (.leaf ((some (.integer 18)))))
                      (.branch 1
                        (.leaf ((some (.mul 329 745))))
                        (.leaf ((some (.mul 746 719))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 81 747))))
                        (.leaf ((some (.add 748 723)))))
                      (.branch 1
                        (.leaf ((some (.mul 84 747))))
                        (.leaf ((some (.add 725 750))))))))
                (.branch 8
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 690 749))))
                        (.leaf ((some (.add 691 751)))))
                      (.branch 1
                        (.leaf ((some (.integer 12))))
                        (.leaf ((some (.mul 2 754))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 631 755))))
                        (.leaf ((some (.integer 8)))))
                      (.branch 1
                        (.leaf ((some (.mul 521 757))))
                        (.leaf ((some (.add 756 758)))))))
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 530 274))))
                        (.leaf ((some (.add 759 760)))))
                      (.branch 1
                        (.leaf ((some (.add 761 692))))
                        (.leaf ((some (.add 762 694))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 763 513))))
                        (.leaf ((some (.mul 329 764)))))
                      (.branch 1
                        (.leaf ((some (.mul 74 765))))
                        (.leaf ((some (.mul 77 5))))))))))))
        (.branch 128
          (.branch 64
            (.branch 32
              (.branch 16
                (.branch 8
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.neg 767))))
                        (.leaf ((some (.add 766 768)))))
                      (.branch 1
                        (.leaf ((some (.mul 74 5))))
                        (.leaf ((some (.mul 77 765))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 770 771))))
                        (.leaf ((some (.add 705 769)))))
                      (.branch 1
                        (.leaf ((some (.add 706 772))))
                        (.leaf ((some (.integer 5)))))))
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 4 775))))
                        (.leaf ((some (.add 776 5)))))
                      (.branch 1
                        (.leaf ((some (.mul 514 274))))
                        (.leaf ((some (.add 777 778))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 517 276))))
                        (.leaf ((some (.add 779 780)))))
                      (.branch 1
                        (.leaf ((some (.mul 524 12))))
                        (.leaf ((some (.add 781 782))))))))
                (.branch 8
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 533 4))))
                        (.leaf ((some (.add 783 784)))))
                      (.branch 1
                        (.leaf ((some (.mul 515 274))))
                        (.leaf ((some (.add 777 786))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 519 276))))
                        (.leaf ((some (.add 787 788)))))
                      (.branch 1
                        (.leaf ((some (.mul 527 12))))
                        (.leaf ((some (.add 789 790)))))))
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 536 4))))
                        (.leaf ((some (.add 791 792)))))
                      (.branch 1
                        (.leaf ((some (.mul 433 785))))
                        (.leaf ((some (.mul 116 794))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 119 5))))
                        (.leaf ((some (.neg 796)))))
                      (.branch 1
                        (.leaf ((some (.add 795 797))))
                        (.leaf ((some (.mul 116 5)))))))))
              (.branch 16
                (.branch 8
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 119 794))))
                        (.leaf ((some (.add 799 800)))))
                      (.branch 1
                        (.leaf ((some (.add 728 798))))
                        (.leaf ((some (.add 729 801))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 339 12))))
                        (.leaf ((some (.mul 804 793)))))
                      (.branch 1
                        (.leaf ((some (.mul 116 805))))
                        (.leaf ((some (.add 806 797)))))))
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 119 805))))
                        (.leaf ((some (.add 799 808)))))
                      (.branch 1
                        (.leaf ((some (.add 736 807))))
                        (.leaf ((some (.add 737 809))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 444 785))))
                        (.leaf ((some (.mul 116 812)))))
                      (.branch 1
                        (.leaf ((some (.add 813 797))))
                        (.leaf ((some (.mul 119 812))))))))
                (.branch 8
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 799 815))))
                        (.leaf ((some (.add 743 814)))))
                      (.branch 1
                        (.leaf ((some (.add 744 816))))
                        (.leaf ((some (.integer 22))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 330 819))))
                        (.leaf ((some (.mul 820 793)))))
                      (.branch 1
                        (.leaf ((some (.mul 116 821))))
                        (.leaf ((some (.add 822 797)))))))
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 119 821))))
                        (.leaf ((some (.add 799 824)))))
                      (.branch 1
                        (.leaf ((some (.add 752 823))))
                        (.leaf ((some (.add 753 825))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.integer 20))))
                        (.leaf ((some (.mul 2 828)))))
                      (.branch 1
                        (.leaf ((some (.add 828 829))))
                        (.leaf ((some (.integer 15))))))))))
            (.branch 32
              (.branch 16
                (.branch 8
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 521 831))))
                        (.leaf ((some (.add 830 832)))))
                      (.branch 1
                        (.leaf ((some (.mul 530 631))))
                        (.leaf ((some (.add 833 834))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 539 775))))
                        (.leaf ((some (.add 835 836)))))
                      (.branch 1
                        (.leaf ((some (.add 837 755))))
                        (.leaf ((some (.add 838 758)))))))
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 839 760))))
                        (.leaf ((some (.add 840 692)))))
                      (.branch 1
                        (.leaf ((some (.add 841 694))))
                        (.leaf ((some (.add 842 513))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 330 843))))
                        (.leaf ((some (.mul 109 844)))))
                      (.branch 1
                        (.leaf ((some (.mul 112 5))))
                        (.leaf ((some (.neg 846))))))))
                (.branch 8
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 845 847))))
                        (.leaf ((some (.mul 109 5)))))
                      (.branch 1
                        (.leaf ((some (.mul 112 844))))
                        (.leaf ((some (.add 849 850))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 773 848))))
                        (.leaf ((some (.add 774 851)))))
                      (.branch 1
                        (.leaf ((some (.mul 4 591))))
                        (.leaf ((some (.add 854 5)))))))
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 514 775))))
                        (.leaf ((some (.add 855 856)))))
                      (.branch 1
                        (.leaf ((some (.mul 517 274))))
                        (.leaf ((some (.add 857 858))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 524 276))))
                        (.leaf ((some (.add 859 860)))))
                      (.branch 1
                        (.leaf ((some (.mul 533 12))))
                        (.leaf ((some (.add 861 862)))))))))
              (.branch 16
                (.branch 8
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 542 4))))
                        (.leaf ((some (.add 863 864)))))
                      (.branch 1
                        (.leaf ((some (.mul 515 775))))
                        (.leaf ((some (.add 855 866))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 519 274))))
                        (.leaf ((some (.add 867 868)))))
                      (.branch 1
                        (.leaf ((some (.mul 527 276))))
                        (.leaf ((some (.add 869 870)))))))
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 536 12))))
                        (.leaf ((some (.add 871 872)))))
                      (.branch 1
                        (.leaf ((some (.mul 545 4))))
                        (.leaf ((some (.add 873 874))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 451 865))))
                        (.leaf ((some (.mul 158 876)))))
                      (.branch 1
                        (.leaf ((some (.mul 161 5))))
                        (.leaf ((some (.neg 878))))))))
                (.branch 8
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 877 879))))
                        (.leaf ((some (.mul 158 5)))))
                      (.branch 1
                        (.leaf ((some (.mul 161 876))))
                        (.leaf ((some (.add 881 882))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 802 880))))
                        (.leaf ((some (.add 803 883)))))
                      (.branch 1
                        (.leaf ((some (.mul 340 12))))
                        (.leaf ((some (.mul 886 875)))))))
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 158 887))))
                        (.leaf ((some (.add 888 879)))))
                      (.branch 1
                        (.leaf ((some (.mul 161 887))))
                        (.leaf ((some (.add 881 890))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 810 889))))
                        (.leaf ((some (.add 811 891)))))
                      (.branch 1
                        (.leaf ((some (.mul 462 865))))
                        (.leaf ((some (.mul 158 894)))))))))))
          (.branch 64
            (.branch 32
              (.branch 16
                (.branch 8
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 895 879))))
                        (.leaf ((some (.mul 161 894)))))
                      (.branch 1
                        (.leaf ((some (.add 881 897))))
                        (.leaf ((some (.add 817 896))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 818 898))))
                        (.leaf ((some (.integer 26)))))
                      (.branch 1
                        (.leaf ((some (.mul 331 901))))
                        (.leaf ((some (.mul 902 875)))))))
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 158 903))))
                        (.leaf ((some (.add 904 879)))))
                      (.branch 1
                        (.leaf ((some (.mul 161 903))))
                        (.leaf ((some (.add 881 906))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 826 905))))
                        (.leaf ((some (.add 827 907)))))
                      (.branch 1
                        (.leaf ((some (.integer 35))))
                        (.leaf ((some (.integer 30))))))))
                (.branch 8
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 2 911))))
                        (.leaf ((some (.add 910 912)))))
                      (.branch 1
                        (.leaf ((some (.integer 24))))
                        (.leaf ((some (.mul 521 914))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 913 915))))
                        (.leaf ((some (.mul 530 745)))))
                      (.branch 1
                        (.leaf ((some (.add 916 917))))
                        (.leaf ((some (.mul 539 754)))))))
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 918 919))))
                        (.leaf ((some (.mul 548 591)))))
                      (.branch 1
                        (.leaf ((some (.add 920 921))))
                        (.leaf ((some (.add 922 829))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 923 832))))
                        (.leaf ((some (.add 924 834)))))
                      (.branch 1
                        (.leaf ((some (.add 925 836))))
                        (.leaf ((some (.add 926 755)))))))))
              (.branch 16
                (.branch 8
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 927 758))))
                        (.leaf ((some (.add 928 760)))))
                      (.branch 1
                        (.leaf ((some (.add 929 692))))
                        (.leaf ((some (.add 930 694))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 931 513))))
                        (.leaf ((some (.mul 331 932)))))
                      (.branch 1
                        (.leaf ((some (.mul 151 933))))
                        (.leaf ((some (.mul 154 5)))))))
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.neg 935))))
                        (.leaf ((some (.add 934 936)))))
                      (.branch 1
                        (.leaf ((some (.mul 151 5))))
                        (.leaf ((some (.mul 154 933))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 938 939))))
                        (.leaf ((some (.add 852 937)))))
                      (.branch 1
                        (.leaf ((some (.add 853 940))))
                        (.leaf ((some (.integer 7))))))))
                (.branch 8
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 4 943))))
                        (.leaf ((some (.add 944 5)))))
                      (.branch 1
                        (.leaf ((some (.mul 514 591))))
                        (.leaf ((some (.add 945 946))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 517 775))))
                        (.leaf ((some (.add 947 948)))))
                      (.branch 1
                        (.leaf ((some (.mul 524 274))))
                        (.leaf ((some (.add 949 950)))))))
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 533 276))))
                        (.leaf ((some (.add 951 952)))))
                      (.branch 1
                        (.leaf ((some (.mul 542 12))))
                        (.leaf ((some (.add 953 954))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 551 4))))
                        (.leaf ((some (.add 955 956)))))
                      (.branch 1
                        (.leaf ((some (.mul 515 591))))
                        (.leaf ((some (.add 945 958))))))))))
            (.branch 32
              (.branch 16
                (.branch 8
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 519 775))))
                        (.leaf ((some (.add 959 960)))))
                      (.branch 1
                        (.leaf ((some (.mul 527 274))))
                        (.leaf ((some (.add 961 962))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 536 276))))
                        (.leaf ((some (.add 963 964)))))
                      (.branch 1
                        (.leaf ((some (.mul 545 12))))
                        (.leaf ((some (.add 965 966)))))))
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 554 4))))
                        (.leaf ((some (.add 967 968)))))
                      (.branch 1
                        (.leaf ((some (.mul 469 957))))
                        (.leaf ((some (.mul 207 970))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 210 5))))
                        (.leaf ((some (.neg 972)))))
                      (.branch 1
                        (.leaf ((some (.add 971 973))))
                        (.leaf ((some (.mul 207 5))))))))
                (.branch 8
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 210 970))))
                        (.leaf ((some (.add 975 976)))))
                      (.branch 1
                        (.leaf ((some (.add 884 974))))
                        (.leaf ((some (.add 885 977))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 341 12))))
                        (.leaf ((some (.mul 980 969)))))
                      (.branch 1
                        (.leaf ((some (.mul 207 981))))
                        (.leaf ((some (.add 982 973)))))))
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 210 981))))
                        (.leaf ((some (.add 975 984)))))
                      (.branch 1
                        (.leaf ((some (.add 892 983))))
                        (.leaf ((some (.add 893 985))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 480 957))))
                        (.leaf ((some (.mul 207 988)))))
                      (.branch 1
                        (.leaf ((some (.add 989 973))))
                        (.leaf ((some (.mul 210 988)))))))))
              (.branch 16
                (.branch 8
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 975 991))))
                        (.leaf ((some (.add 899 990)))))
                      (.branch 1
                        (.leaf ((some (.add 900 992))))
                        (.leaf ((some (.mul 332 911))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 995 969))))
                        (.leaf ((some (.mul 207 996)))))
                      (.branch 1
                        (.leaf ((some (.add 997 973))))
                        (.leaf ((some (.mul 210 996)))))))
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 975 999))))
                        (.leaf ((some (.add 908 998)))))
                      (.branch 1
                        (.leaf ((some (.add 909 1000))))
                        (.leaf ((some (.integer 56))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.integer 42))))
                        (.leaf ((some (.mul 2 1004)))))
                      (.branch 1
                        (.leaf ((some (.add 1003 1005))))
                        (.leaf ((some (.mul 521 910))))))))
                (.branch 8
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1006 1007))))
                        (.leaf ((some (.integer 28)))))
                      (.branch 1
                        (.leaf ((some (.mul 530 1009))))
                        (.leaf ((some (.add 1008 1010))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.integer 21))))
                        (.leaf ((some (.mul 539 1012)))))
                      (.branch 1
                        (.leaf ((some (.add 1011 1013))))
                        (.leaf ((some (.mul 548 683)))))))
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1014 1015))))
                        (.leaf ((some (.mul 557 943)))))
                      (.branch 1
                        (.leaf ((some (.add 1016 1017))))
                        (.leaf ((some (.add 1018 912))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1019 915))))
                        (.leaf ((some (.add 1020 917)))))
                      (.branch 1
                        (.leaf ((some (.add 1021 919))))
                        (.branch 1
                          (.leaf ((some (.add 1022 921))))
                          (.leaf ((some (.add 1023 829)))))))))))))))
    (.branch 512
      (.branch 256
        (.branch 128
          (.branch 64
            (.branch 32
              (.branch 16
                (.branch 8
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1024 832))))
                        (.leaf ((some (.add 1025 834)))))
                      (.branch 1
                        (.leaf ((some (.add 1026 836))))
                        (.leaf ((some (.add 1027 755))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1028 758))))
                        (.leaf ((some (.add 1029 760)))))
                      (.branch 1
                        (.leaf ((some (.add 1030 692))))
                        (.leaf ((some (.add 1031 694)))))))
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1032 513))))
                        (.leaf ((some (.mul 332 1033)))))
                      (.branch 1
                        (.leaf ((some (.mul 200 1034))))
                        (.leaf ((some (.mul 203 5))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.neg 1036))))
                        (.leaf ((some (.add 1035 1037)))))
                      (.branch 1
                        (.leaf ((some (.mul 200 5))))
                        (.leaf ((some (.mul 203 1034))))))))
                (.branch 8
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1039 1040))))
                        (.leaf ((some (.add 941 1038)))))
                      (.branch 1
                        (.leaf ((some (.add 942 1041))))
                        (.leaf ((some (.mul 4 757))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1044 5))))
                        (.leaf ((some (.mul 514 943)))))
                      (.branch 1
                        (.leaf ((some (.add 1045 1046))))
                        (.leaf ((some (.mul 517 591)))))))
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1047 1048))))
                        (.leaf ((some (.mul 524 775)))))
                      (.branch 1
                        (.leaf ((some (.add 1049 1050))))
                        (.leaf ((some (.mul 533 274))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1051 1052))))
                        (.leaf ((some (.mul 542 276)))))
                      (.branch 1
                        (.leaf ((some (.add 1053 1054))))
                        (.leaf ((some (.mul 551 12)))))))))
              (.branch 16
                (.branch 8
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1055 1056))))
                        (.leaf ((some (.mul 560 4)))))
                      (.branch 1
                        (.leaf ((some (.add 1057 1058))))
                        (.leaf ((some (.mul 515 943))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1045 1060))))
                        (.leaf ((some (.mul 519 591)))))
                      (.branch 1
                        (.leaf ((some (.add 1061 1062))))
                        (.leaf ((some (.mul 527 775)))))))
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1063 1064))))
                        (.leaf ((some (.mul 536 274)))))
                      (.branch 1
                        (.leaf ((some (.add 1065 1066))))
                        (.leaf ((some (.mul 545 276))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1067 1068))))
                        (.leaf ((some (.mul 554 12)))))
                      (.branch 1
                        (.leaf ((some (.add 1069 1070))))
                        (.leaf ((some (.mul 563 4))))))))
                (.branch 8
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1071 1072))))
                        (.leaf ((some (.mul 487 1059)))))
                      (.branch 1
                        (.leaf ((some (.mul 263 1074))))
                        (.leaf ((some (.mul 266 5))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.neg 1076))))
                        (.leaf ((some (.add 1075 1077)))))
                      (.branch 1
                        (.leaf ((some (.mul 263 5))))
                        (.leaf ((some (.mul 266 1074)))))))
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1079 1080))))
                        (.leaf ((some (.add 978 1078)))))
                      (.branch 1
                        (.leaf ((some (.add 979 1081))))
                        (.leaf ((some (.mul 342 12))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 1084 1073))))
                        (.leaf ((some (.mul 263 1085)))))
                      (.branch 1
                        (.leaf ((some (.add 1086 1077))))
                        (.leaf ((some (.mul 266 1085))))))))))
            (.branch 32
              (.branch 16
                (.branch 8
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1079 1088))))
                        (.leaf ((some (.add 986 1087)))))
                      (.branch 1
                        (.leaf ((some (.add 987 1089))))
                        (.leaf ((some (.mul 498 1059))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 263 1092))))
                        (.leaf ((some (.add 1093 1077)))))
                      (.branch 1
                        (.leaf ((some (.mul 266 1092))))
                        (.leaf ((some (.add 1079 1095)))))))
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 993 1094))))
                        (.leaf ((some (.add 994 1096)))))
                      (.branch 1
                        (.leaf ((some (.integer 34))))
                        (.leaf ((some (.mul 333 1099))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 1100 1073))))
                        (.leaf ((some (.mul 263 1101)))))
                      (.branch 1
                        (.leaf ((some (.add 1102 1077))))
                        (.leaf ((some (.mul 266 1101))))))))
                (.branch 8
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1079 1104))))
                        (.leaf ((some (.add 1001 1103)))))
                      (.branch 1
                        (.leaf ((some (.add 1002 1105))))
                        (.leaf ((some (.integer 84))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 2 1003))))
                        (.leaf ((some (.add 1108 1109)))))
                      (.branch 1
                        (.leaf ((some (.integer 48))))
                        (.leaf ((some (.mul 521 1111)))))))
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1110 1112))))
                        (.leaf ((some (.integer 40)))))
                      (.branch 1
                        (.leaf ((some (.mul 530 1114))))
                        (.leaf ((some (.add 1113 1115))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.integer 32))))
                        (.leaf ((some (.mul 539 1117)))))
                      (.branch 1
                        (.leaf ((some (.add 1116 1118))))
                        (.leaf ((some (.mul 548 914)))))))))
              (.branch 16
                (.branch 8
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1119 1120))))
                        (.leaf ((some (.integer 16)))))
                      (.branch 1
                        (.leaf ((some (.mul 557 1122))))
                        (.leaf ((some (.add 1121 1123))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 566 757))))
                        (.leaf ((some (.add 1124 1125)))))
                      (.branch 1
                        (.leaf ((some (.add 1126 1005))))
                        (.leaf ((some (.add 1127 1007)))))))
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1128 1010))))
                        (.leaf ((some (.add 1129 1013)))))
                      (.branch 1
                        (.leaf ((some (.add 1130 1015))))
                        (.leaf ((some (.add 1131 1017))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1132 912))))
                        (.leaf ((some (.add 1133 915)))))
                      (.branch 1
                        (.leaf ((some (.add 1134 917))))
                        (.leaf ((some (.add 1135 919))))))))
                (.branch 8
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1136 921))))
                        (.leaf ((some (.add 1137 829)))))
                      (.branch 1
                        (.leaf ((some (.add 1138 832))))
                        (.leaf ((some (.add 1139 834))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1140 836))))
                        (.leaf ((some (.add 1141 755)))))
                      (.branch 1
                        (.leaf ((some (.add 1142 758))))
                        (.leaf ((some (.add 1143 760)))))))
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1144 692))))
                        (.leaf ((some (.add 1145 694)))))
                      (.branch 1
                        (.leaf ((some (.add 1146 513))))
                        (.leaf ((some (.mul 333 1147))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 256 1148))))
                        (.leaf ((some (.mul 259 5)))))
                      (.branch 1
                        (.leaf ((some (.neg 1150))))
                        (.leaf ((some (.add 1149 1151)))))))))))
          (.branch 64
            (.branch 32
              (.branch 16
                (.branch 8
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 256 5))))
                        (.leaf ((some (.mul 259 1148)))))
                      (.branch 1
                        (.leaf ((some (.add 1153 1154))))
                        (.leaf ((some (.add 1042 1152))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1043 1155))))
                        (.leaf ((some (.input 8)))))
                      (.branch 1
                        (.leaf ((some (.add 1082 1158))))
                        (.leaf ((some (.input 9)))))))
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1083 1160))))
                        (.leaf ((some (.input 10)))))
                      (.branch 1
                        (.leaf ((some (.add 1090 1162))))
                        (.leaf ((some (.input 11))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1091 1164))))
                        (.leaf ((some (.input 12)))))
                      (.branch 1
                        (.leaf ((some (.add 1097 1166))))
                        (.leaf ((some (.input 13))))))))
                (.branch 8
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1098 1168))))
                        (.leaf ((some (.input 14)))))
                      (.branch 1
                        (.leaf ((some (.add 1106 1170))))
                        (.leaf ((some (.input 15))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1107 1172))))
                        (.leaf ((some (.input 16)))))
                      (.branch 1
                        (.leaf ((some (.add 1156 1174))))
                        (.leaf ((some (.input 17)))))))
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1157 1176))))
                        (.leaf ((some (.neg 508)))))
                      (.branch 1
                        (.leaf ((some (.mul 506 1175))))
                        (.leaf ((some (.mul 1178 1177))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.neg 1180))))
                        (.leaf ((some (.add 1179 1181)))))
                      (.branch 1
                        (.leaf ((some (.mul 506 1177))))
                        (.leaf ((some (.mul 1178 1175)))))))))
              (.branch 16
                (.branch 8
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1183 1184))))
                        (.leaf ((some (.mul 1182 274)))))
                      (.branch 1
                        (.leaf ((some (.mul 1185 5))))
                        (.leaf ((some (.neg 1187))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1186 1188))))
                        (.leaf ((some (.mul 1182 5)))))
                      (.branch 1
                        (.leaf ((some (.mul 1185 274))))
                        (.leaf ((some (.add 1190 1191)))))))
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.pow 1159 2))))
                        (.leaf ((some (.pow 1161 2)))))
                      (.branch 1
                        (.leaf ((some (.add 1193 1194))))
                        (.leaf ((some (.add 2 4))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.inv 12 3))))
                        (.leaf ((some (.mul 1196 1197)))))
                      (.branch 1
                        (.leaf ((some (.mul 1195 1198))))
                        (.leaf ((some (.pow 1163 2))))))))
                (.branch 8
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.pow 1165 2))))
                        (.leaf ((some (.add 1200 1201)))))
                      (.branch 1
                        (.leaf ((some (.add 4 529))))
                        (.leaf ((some (.mul 1203 1197))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 1202 1204))))
                        (.leaf ((some (.add 1199 1205)))))
                      (.branch 1
                        (.leaf ((some (.integer 25))))
                        (.leaf ((some (.inv 1207 4)))))))
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 914 1208))))
                        (.leaf ((some (.mul 1206 1209)))))
                      (.branch 1
                        (.leaf ((some (.add 1210 1189))))
                        (.leaf ((some (.neg 1192))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.neg 1189))))
                        (.leaf ((some (.add 1210 1213)))))
                      (.branch 1
                        (.leaf ((some (.mul 506 1159))))
                        (.leaf ((some (.mul 1178 1161))))))))))
            (.branch 32
              (.branch 16
                (.branch 8
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.neg 1216))))
                        (.leaf ((some (.add 1215 1217)))))
                      (.branch 1
                        (.leaf ((some (.mul 506 1161))))
                        (.leaf ((some (.mul 1178 1159))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1219 1220))))
                        (.leaf ((some (.mul 1218 12)))))
                      (.branch 1
                        (.leaf ((some (.mul 1221 5))))
                        (.leaf ((some (.neg 1223)))))))
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1222 1224))))
                        (.leaf ((some (.mul 1218 5)))))
                      (.branch 1
                        (.leaf ((some (.mul 1221 12))))
                        (.leaf ((some (.add 1226 1227))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.neg 1228))))
                        (.leaf ((some (.mul 506 1163)))))
                      (.branch 1
                        (.leaf ((some (.mul 1178 1165))))
                        (.leaf ((some (.neg 1231))))))))
                (.branch 8
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1230 1232))))
                        (.leaf ((some (.mul 506 1165)))))
                      (.branch 1
                        (.leaf ((some (.mul 1178 1163))))
                        (.leaf ((some (.add 1234 1235))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 1233 12))))
                        (.leaf ((some (.mul 1236 5)))))
                      (.branch 1
                        (.leaf ((some (.neg 1238))))
                        (.leaf ((some (.add 1237 1239)))))))
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 1233 5))))
                        (.leaf ((some (.mul 1236 12)))))
                      (.branch 1
                        (.leaf ((some (.add 1241 1242))))
                        (.leaf ((some (.neg 1243))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.neg 1240))))
                        (.leaf ((some (.neg 512)))))
                      (.branch 1
                        (.leaf ((some (.mul 510 1159))))
                        (.leaf ((some (.mul 1246 1161)))))))))
              (.branch 16
                (.branch 8
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.neg 1248))))
                        (.leaf ((some (.add 1247 1249)))))
                      (.branch 1
                        (.leaf ((some (.mul 510 1161))))
                        (.leaf ((some (.mul 1246 1159))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1251 1252))))
                        (.leaf ((some (.mul 506 1167)))))
                      (.branch 1
                        (.leaf ((some (.mul 1178 1169))))
                        (.leaf ((some (.neg 1255)))))))
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1254 1256))))
                        (.leaf ((some (.mul 506 1169)))))
                      (.branch 1
                        (.leaf ((some (.mul 1178 1167))))
                        (.leaf ((some (.add 1258 1259))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1250 1257))))
                        (.leaf ((some (.add 1253 1260)))))
                      (.branch 1
                        (.leaf ((some (.mul 1261 12))))
                        (.leaf ((some (.mul 1262 5))))))))
                (.branch 8
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.neg 1264))))
                        (.leaf ((some (.add 1263 1265)))))
                      (.branch 1
                        (.leaf ((some (.mul 1261 5))))
                        (.leaf ((some (.mul 1262 12))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1267 1268))))
                        (.leaf ((some (.neg 1269)))))
                      (.branch 1
                        (.leaf ((some (.mul 510 1163))))
                        (.leaf ((some (.mul 1246 1165)))))))
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.neg 1272))))
                        (.leaf ((some (.add 1271 1273)))))
                      (.branch 1
                        (.leaf ((some (.mul 510 1165))))
                        (.leaf ((some (.mul 1246 1163))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1275 1276))))
                        (.leaf ((some (.mul 506 1171)))))
                      (.branch 1
                        (.leaf ((some (.mul 1178 1173))))
                        (.leaf ((some (.neg 1279))))))))))))
        (.branch 128
          (.branch 64
            (.branch 32
              (.branch 16
                (.branch 8
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1278 1280))))
                        (.leaf ((some (.mul 506 1173)))))
                      (.branch 1
                        (.leaf ((some (.mul 1178 1171))))
                        (.leaf ((some (.add 1282 1283))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1274 1281))))
                        (.leaf ((some (.add 1277 1284)))))
                      (.branch 1
                        (.leaf ((some (.mul 1285 12))))
                        (.leaf ((some (.mul 1286 5)))))))
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.neg 1288))))
                        (.leaf ((some (.add 1287 1289)))))
                      (.branch 1
                        (.leaf ((some (.mul 1285 5))))
                        (.leaf ((some (.mul 1286 12))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1291 1292))))
                        (.leaf ((some (.neg 1293)))))
                      (.branch 1
                        (.leaf ((some (.neg 1290))))
                        (.leaf ((some (.pow 1225 2))))))))
                (.branch 8
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 1225 1229))))
                        (.leaf ((some (.pow 1229 2)))))
                      (.branch 1
                        (.leaf ((some (.mul 1296 1198))))
                        (.leaf ((some (.mul 1297 1198))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 1298 1198))))
                        (.leaf ((some (.pow 1244 2)))))
                      (.branch 1
                        (.leaf ((some (.mul 1244 1245))))
                        (.leaf ((some (.pow 1245 2)))))))
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 1302 1204))))
                        (.leaf ((some (.mul 1303 1204)))))
                      (.branch 1
                        (.leaf ((some (.mul 1304 1204))))
                        (.leaf ((some (.add 1299 1305))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1300 1306))))
                        (.leaf ((some (.add 1301 1307)))))
                      (.branch 1
                        (.leaf ((some (.pow 1266 2))))
                        (.leaf ((some (.mul 1266 1270)))))))))
              (.branch 16
                (.branch 8
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.pow 1270 2))))
                        (.leaf ((some (.mul 1311 1198)))))
                      (.branch 1
                        (.leaf ((some (.mul 1312 1198))))
                        (.leaf ((some (.mul 1313 1198))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.pow 1294 2))))
                        (.leaf ((some (.mul 1294 1295)))))
                      (.branch 1
                        (.leaf ((some (.pow 1295 2))))
                        (.leaf ((some (.mul 1317 1204)))))))
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 1318 1204))))
                        (.leaf ((some (.mul 1319 1204)))))
                      (.branch 1
                        (.leaf ((some (.add 1314 1320))))
                        (.leaf ((some (.add 1315 1321))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1316 1322))))
                        (.leaf ((some (.inv 274 5)))))
                      (.branch 1
                        (.leaf ((some (.mul 943 1326))))
                        (.leaf ((some (.mul 1308 1327))))))))
                (.branch 8
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 1309 1327))))
                        (.leaf ((some (.mul 1310 1327)))))
                      (.branch 1
                        (.leaf ((some (.add 1211 1328))))
                        (.leaf ((some (.add 1212 1329))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1214 1330))))
                        (.leaf ((some (.integer 31)))))
                      (.branch 1
                        (.leaf ((some (.integer 4000))))
                        (.leaf ((some (.inv 1335 6)))))))
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 1334 1336))))
                        (.leaf ((some (.mul 1323 1337)))))
                      (.branch 1
                        (.leaf ((some (.mul 1324 1337))))
                        (.leaf ((some (.mul 1325 1337))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1331 1338))))
                        (.leaf ((some (.add 1332 1339)))))
                      (.branch 1
                        (.leaf ((some (.add 1333 1340))))
                        (.leaf ((some (.mul 3 274))))))))))
            (.branch 32
              (.branch 16
                (.branch 8
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1344 277))))
                        (.leaf ((some (.add 1344 7)))))
                      (.branch 1
                        (.leaf ((some (.add 1344 280))))
                        (.leaf ((some (.mul 1347 1345))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1348 7))))
                        (.leaf ((some (.mul 1347 1346)))))
                      (.branch 1
                        (.leaf ((some (.add 1350 7))))
                        (.leaf ((some (.mul 1347 1349)))))))
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.neg 1345))))
                        (.leaf ((some (.add 1352 1353)))))
                      (.branch 1
                        (.leaf ((some (.mul 1347 1351))))
                        (.leaf ((some (.neg 1346))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1355 1356))))
                        (.leaf ((some (.mul 1347 1354)))))
                      (.branch 1
                        (.leaf ((some (.neg 1349))))
                        (.leaf ((some (.add 1358 1359))))))))
                (.branch 8
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 1347 1357))))
                        (.leaf ((some (.neg 1351)))))
                      (.branch 1
                        (.leaf ((some (.add 1361 1362))))
                        (.leaf ((some (.mul 1347 1360))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.neg 1354))))
                        (.leaf ((some (.add 1364 1365)))))
                      (.branch 1
                        (.leaf ((some (.mul 1347 1363))))
                        (.leaf ((some (.neg 1357)))))))
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1367 1368))))
                        (.leaf ((some (.mul 1347 1366)))))
                      (.branch 1
                        (.leaf ((some (.neg 1360))))
                        (.leaf ((some (.add 1370 1371))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 1347 1369))))
                        (.leaf ((some (.neg 1363)))))
                      (.branch 1
                        (.leaf ((some (.add 1373 1374))))
                        (.leaf ((some (.mul 1347 1372)))))))))
              (.branch 16
                (.branch 8
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.neg 1366))))
                        (.leaf ((some (.add 1376 1377)))))
                      (.branch 1
                        (.leaf ((some (.mul 1347 1375))))
                        (.leaf ((some (.neg 1369))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1379 1380))))
                        (.leaf ((some (.mul 1347 1378)))))
                      (.branch 1
                        (.leaf ((some (.neg 1372))))
                        (.leaf ((some (.add 1382 1383)))))))
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 1347 1381))))
                        (.leaf ((some (.neg 1375)))))
                      (.branch 1
                        (.leaf ((some (.add 1385 1386))))
                        (.leaf ((some (.sqrt 3 7))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.neg 3))))
                        (.leaf ((some (.add 4 1389)))))
                      (.branch 1
                        (.leaf ((some (.sqrt 1390 8))))
                        (.leaf ((some (.mul 1388 4))))))))
                (.branch 8
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 1388 1345))))
                        (.leaf ((some (.mul 1388 1349)))))
                      (.branch 1
                        (.leaf ((some (.mul 1388 1354))))
                        (.leaf ((some (.mul 1388 1360))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 1388 1366))))
                        (.leaf ((some (.mul 1388 1372)))))
                      (.branch 1
                        (.leaf ((some (.mul 1388 1378))))
                        (.leaf ((some (.mul 1388 1384)))))))
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 1391 4))))
                        (.leaf ((some (.mul 1391 1346)))))
                      (.branch 1
                        (.leaf ((some (.mul 1391 1351))))
                        (.leaf ((some (.mul 1391 1357))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 1391 1363))))
                        (.leaf ((some (.mul 1391 1369)))))
                      (.branch 1
                        (.leaf ((some (.mul 1391 1375))))
                        (.leaf ((some (.mul 1391 1381)))))))))))
          (.branch 64
            (.branch 32
              (.branch 16
                (.branch 8
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 1391 1387))))
                        (.leaf ((some (.mul 1392 12)))))
                      (.branch 1
                        (.leaf ((some (.mul 4 1410))))
                        (.leaf ((some (.add 1411 346))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 5 1410))))
                        (.leaf ((some (.add 348 1413)))))
                      (.branch 1
                        (.leaf ((some (.add 5 1412))))
                        (.leaf ((some (.add 5 1414)))))))
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 1401 353))))
                        (.leaf ((some (.mul 4 1417)))))
                      (.branch 1
                        (.leaf ((some (.add 1418 346))))
                        (.leaf ((some (.mul 5 1417))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 348 1420))))
                        (.leaf ((some (.add 5 1419)))))
                      (.branch 1
                        (.leaf ((some (.add 5 1421))))
                        (.leaf ((some (.mul 1393 12))))))))
                (.branch 8
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 25 1424))))
                        (.leaf ((some (.add 1425 364)))))
                      (.branch 1
                        (.leaf ((some (.mul 28 1424))))
                        (.leaf ((some (.add 366 1427))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1415 1426))))
                        (.leaf ((some (.add 1416 1428)))))
                      (.branch 1
                        (.leaf ((some (.mul 1402 371))))
                        (.leaf ((some (.mul 25 1431)))))))
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1432 364))))
                        (.leaf ((some (.mul 28 1431)))))
                      (.branch 1
                        (.leaf ((some (.add 366 1434))))
                        (.leaf ((some (.add 1422 1433))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1423 1435))))
                        (.leaf ((some (.mul 1394 12)))))
                      (.branch 1
                        (.leaf ((some (.mul 39 1438))))
                        (.leaf ((some (.add 1439 382)))))))))
              (.branch 16
                (.branch 8
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 42 1438))))
                        (.leaf ((some (.add 384 1441)))))
                      (.branch 1
                        (.leaf ((some (.add 1429 1440))))
                        (.leaf ((some (.add 1430 1442))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 1403 389))))
                        (.leaf ((some (.mul 39 1445)))))
                      (.branch 1
                        (.leaf ((some (.add 1446 382))))
                        (.leaf ((some (.mul 42 1445)))))))
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 384 1448))))
                        (.leaf ((some (.add 1436 1447)))))
                      (.branch 1
                        (.leaf ((some (.add 1437 1449))))
                        (.leaf ((some (.mul 1395 12))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 60 1452))))
                        (.leaf ((some (.add 1453 400)))))
                      (.branch 1
                        (.leaf ((some (.mul 63 1452))))
                        (.leaf ((some (.add 402 1455))))))))
                (.branch 8
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1443 1454))))
                        (.leaf ((some (.add 1444 1456)))))
                      (.branch 1
                        (.leaf ((some (.mul 1404 407))))
                        (.leaf ((some (.mul 60 1459))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1460 400))))
                        (.leaf ((some (.mul 63 1459)))))
                      (.branch 1
                        (.leaf ((some (.add 402 1462))))
                        (.leaf ((some (.add 1450 1461)))))))
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1451 1463))))
                        (.leaf ((some (.mul 1396 12)))))
                      (.branch 1
                        (.leaf ((some (.mul 88 1466))))
                        (.leaf ((some (.add 1467 418))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 91 1466))))
                        (.leaf ((some (.add 420 1469)))))
                      (.branch 1
                        (.leaf ((some (.add 1457 1468))))
                        (.leaf ((some (.add 1458 1470))))))))))
            (.branch 32
              (.branch 16
                (.branch 8
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 1405 425))))
                        (.leaf ((some (.mul 88 1473)))))
                      (.branch 1
                        (.leaf ((some (.add 1474 418))))
                        (.leaf ((some (.mul 91 1473))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 420 1476))))
                        (.leaf ((some (.add 1464 1475)))))
                      (.branch 1
                        (.leaf ((some (.add 1465 1477))))
                        (.leaf ((some (.mul 1397 12)))))))
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 123 1480))))
                        (.leaf ((some (.add 1481 436)))))
                      (.branch 1
                        (.leaf ((some (.mul 126 1480))))
                        (.leaf ((some (.add 438 1483))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1471 1482))))
                        (.leaf ((some (.add 1472 1484)))))
                      (.branch 1
                        (.leaf ((some (.mul 1406 443))))
                        (.leaf ((some (.mul 123 1487))))))))
                (.branch 8
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1488 436))))
                        (.leaf ((some (.mul 126 1487)))))
                      (.branch 1
                        (.leaf ((some (.add 438 1490))))
                        (.leaf ((some (.add 1478 1489))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1479 1491))))
                        (.leaf ((some (.mul 1398 12)))))
                      (.branch 1
                        (.leaf ((some (.mul 165 1494))))
                        (.leaf ((some (.add 1495 454)))))))
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 168 1494))))
                        (.leaf ((some (.add 456 1497)))))
                      (.branch 1
                        (.leaf ((some (.add 1485 1496))))
                        (.leaf ((some (.add 1486 1498))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 1407 461))))
                        (.leaf ((some (.mul 165 1501)))))
                      (.branch 1
                        (.leaf ((some (.add 1502 454))))
                        (.leaf ((some (.mul 168 1501)))))))))
              (.branch 16
                (.branch 8
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 456 1504))))
                        (.leaf ((some (.add 1492 1503)))))
                      (.branch 1
                        (.leaf ((some (.add 1493 1505))))
                        (.leaf ((some (.mul 1399 12))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 214 1508))))
                        (.leaf ((some (.add 1509 472)))))
                      (.branch 1
                        (.leaf ((some (.mul 217 1508))))
                        (.leaf ((some (.add 474 1511)))))))
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1499 1510))))
                        (.leaf ((some (.add 1500 1512)))))
                      (.branch 1
                        (.leaf ((some (.mul 1408 479))))
                        (.leaf ((some (.mul 214 1515))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1516 472))))
                        (.leaf ((some (.mul 217 1515)))))
                      (.branch 1
                        (.leaf ((some (.add 474 1518))))
                        (.leaf ((some (.add 1506 1517))))))))
                (.branch 8
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1507 1519))))
                        (.leaf ((some (.mul 1400 12)))))
                      (.branch 1
                        (.leaf ((some (.mul 270 1522))))
                        (.leaf ((some (.add 1523 490))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 273 1522))))
                        (.leaf ((some (.add 492 1525)))))
                      (.branch 1
                        (.leaf ((some (.add 1513 1524))))
                        (.leaf ((some (.add 1514 1526)))))))
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 1409 497))))
                        (.leaf ((some (.mul 270 1529)))))
                      (.branch 1
                        (.leaf ((some (.add 1530 490))))
                        (.leaf ((some (.mul 273 1529))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 492 1532))))
                        (.leaf ((some (.add 1520 1531)))))
                      (.branch 1
                        (.leaf ((some (.add 1521 1533))))
                        (.leaf ((some (.input 18)))))))))))))
      (.branch 256
        (.branch 128
          (.branch 64
            (.branch 32
              (.branch 16
                (.branch 8
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1527 1536))))
                        (.leaf ((some (.input 19)))))
                      (.branch 1
                        (.leaf ((some (.add 1528 1538))))
                        (.leaf ((some (.input 20))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1534 1540))))
                        (.leaf ((some (.input 21)))))
                      (.branch 1
                        (.leaf ((some (.add 1535 1542))))
                        (.leaf ((some (.mul 1424 568)))))))
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 4 1544))))
                        (.leaf ((some (.add 1545 346)))))
                      (.branch 1
                        (.leaf ((some (.mul 5 1544))))
                        (.leaf ((some (.add 348 1547))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 5 1546))))
                        (.leaf ((some (.add 5 1548)))))
                      (.branch 1
                        (.leaf ((some (.mul 1402 12))))
                        (.leaf ((some (.mul 1551 568))))))))
                (.branch 8
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 4 1552))))
                        (.leaf ((some (.add 1553 346)))))
                      (.branch 1
                        (.leaf ((some (.mul 5 1552))))
                        (.leaf ((some (.add 348 1555))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 5 1554))))
                        (.leaf ((some (.add 5 1556)))))
                      (.branch 1
                        (.leaf ((some (.mul 1431 568))))
                        (.leaf ((some (.mul 4 1559)))))))
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1560 346))))
                        (.leaf ((some (.mul 5 1559)))))
                      (.branch 1
                        (.leaf ((some (.add 348 1562))))
                        (.leaf ((some (.add 5 1561))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 5 1563))))
                        (.leaf ((some (.mul 1393 591)))))
                      (.branch 1
                        (.leaf ((some (.mul 1566 568))))
                        (.leaf ((some (.mul 4 1567)))))))))
              (.branch 16
                (.branch 8
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1568 346))))
                        (.leaf ((some (.mul 5 1567)))))
                      (.branch 1
                        (.leaf ((some (.add 348 1570))))
                        (.leaf ((some (.add 5 1569))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 5 1571))))
                        (.leaf ((some (.mul 1438 603)))))
                      (.branch 1
                        (.leaf ((some (.mul 32 1574))))
                        (.leaf ((some (.add 1575 609)))))))
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 35 1574))))
                        (.leaf ((some (.add 611 1577)))))
                      (.branch 1
                        (.leaf ((some (.add 1549 1576))))
                        (.leaf ((some (.add 1550 1578))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 1403 12))))
                        (.leaf ((some (.mul 1581 605)))))
                      (.branch 1
                        (.leaf ((some (.mul 32 1582))))
                        (.leaf ((some (.add 1583 609))))))))
                (.branch 8
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 35 1582))))
                        (.leaf ((some (.add 611 1585)))))
                      (.branch 1
                        (.leaf ((some (.add 1557 1584))))
                        (.leaf ((some (.add 1558 1586))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 1445 603))))
                        (.leaf ((some (.mul 32 1589)))))
                      (.branch 1
                        (.leaf ((some (.add 1590 609))))
                        (.leaf ((some (.mul 35 1589)))))))
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 611 1592))))
                        (.leaf ((some (.add 1564 1591)))))
                      (.branch 1
                        (.leaf ((some (.add 1565 1593))))
                        (.leaf ((some (.mul 1394 631))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 1596 605))))
                        (.leaf ((some (.mul 32 1597)))))
                      (.branch 1
                        (.leaf ((some (.add 1598 609))))
                        (.leaf ((some (.mul 35 1597))))))))))
            (.branch 32
              (.branch 16
                (.branch 8
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 611 1600))))
                        (.leaf ((some (.add 1572 1599)))))
                      (.branch 1
                        (.leaf ((some (.add 1573 1601))))
                        (.leaf ((some (.mul 1394 640))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 25 1604))))
                        (.leaf ((some (.add 1605 364)))))
                      (.branch 1
                        (.leaf ((some (.mul 28 1604))))
                        (.leaf ((some (.add 366 1607)))))))
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 5 1606))))
                        (.leaf ((some (.add 5 1608)))))
                      (.branch 1
                        (.leaf ((some (.mul 1452 653))))
                        (.leaf ((some (.mul 53 1611))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1612 661))))
                        (.leaf ((some (.mul 56 1611)))))
                      (.branch 1
                        (.leaf ((some (.add 663 1614))))
                        (.leaf ((some (.add 1579 1613))))))))
                (.branch 8
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1580 1615))))
                        (.leaf ((some (.mul 1404 12)))))
                      (.branch 1
                        (.leaf ((some (.mul 1618 657))))
                        (.leaf ((some (.mul 53 1619))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1620 661))))
                        (.leaf ((some (.mul 56 1619)))))
                      (.branch 1
                        (.leaf ((some (.add 663 1622))))
                        (.leaf ((some (.add 1587 1621)))))))
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1588 1623))))
                        (.leaf ((some (.mul 1459 653)))))
                      (.branch 1
                        (.leaf ((some (.mul 53 1626))))
                        (.leaf ((some (.add 1627 661))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 56 1626))))
                        (.leaf ((some (.add 663 1629)))))
                      (.branch 1
                        (.leaf ((some (.add 1594 1628))))
                        (.leaf ((some (.add 1595 1630)))))))))
              (.branch 16
                (.branch 8
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 1395 683))))
                        (.leaf ((some (.mul 1633 657)))))
                      (.branch 1
                        (.leaf ((some (.mul 53 1634))))
                        (.leaf ((some (.add 1635 661))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 56 1634))))
                        (.leaf ((some (.add 663 1637)))))
                      (.branch 1
                        (.leaf ((some (.add 1602 1636))))
                        (.leaf ((some (.add 1603 1638)))))))
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 1395 696))))
                        (.leaf ((some (.mul 46 1641)))))
                      (.branch 1
                        (.leaf ((some (.add 1642 700))))
                        (.leaf ((some (.mul 49 1641))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 702 1644))))
                        (.leaf ((some (.add 1609 1643)))))
                      (.branch 1
                        (.leaf ((some (.add 1610 1645))))
                        (.leaf ((some (.mul 1466 713))))))))
                (.branch 8
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 81 1648))))
                        (.leaf ((some (.add 1649 723)))))
                      (.branch 1
                        (.leaf ((some (.mul 84 1648))))
                        (.leaf ((some (.add 725 1651))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1616 1650))))
                        (.leaf ((some (.add 1617 1652)))))
                      (.branch 1
                        (.leaf ((some (.mul 1405 12))))
                        (.leaf ((some (.mul 1655 719)))))))
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 81 1656))))
                        (.leaf ((some (.add 1657 723)))))
                      (.branch 1
                        (.leaf ((some (.mul 84 1656))))
                        (.leaf ((some (.add 725 1659))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1624 1658))))
                        (.leaf ((some (.add 1625 1660)))))
                      (.branch 1
                        (.leaf ((some (.mul 1473 713))))
                        (.leaf ((some (.mul 81 1663)))))))))))
          (.branch 64
            (.branch 32
              (.branch 16
                (.branch 8
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1664 723))))
                        (.leaf ((some (.mul 84 1663)))))
                      (.branch 1
                        (.leaf ((some (.add 725 1666))))
                        (.leaf ((some (.add 1631 1665))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1632 1667))))
                        (.leaf ((some (.mul 1396 745)))))
                      (.branch 1
                        (.leaf ((some (.mul 1670 719))))
                        (.leaf ((some (.mul 81 1671)))))))
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1672 723))))
                        (.leaf ((some (.mul 84 1671)))))
                      (.branch 1
                        (.leaf ((some (.add 725 1674))))
                        (.leaf ((some (.add 1639 1673))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1640 1675))))
                        (.leaf ((some (.mul 1396 764)))))
                      (.branch 1
                        (.leaf ((some (.mul 74 1678))))
                        (.leaf ((some (.add 1679 768))))))))
                (.branch 8
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 77 1678))))
                        (.leaf ((some (.add 770 1681)))))
                      (.branch 1
                        (.leaf ((some (.add 1646 1680))))
                        (.leaf ((some (.add 1647 1682))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 1480 785))))
                        (.leaf ((some (.mul 116 1685)))))
                      (.branch 1
                        (.leaf ((some (.add 1686 797))))
                        (.leaf ((some (.mul 119 1685)))))))
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 799 1688))))
                        (.leaf ((some (.add 1653 1687)))))
                      (.branch 1
                        (.leaf ((some (.add 1654 1689))))
                        (.leaf ((some (.mul 1406 12))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 1692 793))))
                        (.leaf ((some (.mul 116 1693)))))
                      (.branch 1
                        (.leaf ((some (.add 1694 797))))
                        (.leaf ((some (.mul 119 1693)))))))))
              (.branch 16
                (.branch 8
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 799 1696))))
                        (.leaf ((some (.add 1661 1695)))))
                      (.branch 1
                        (.leaf ((some (.add 1662 1697))))
                        (.leaf ((some (.mul 1487 785))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 116 1700))))
                        (.leaf ((some (.add 1701 797)))))
                      (.branch 1
                        (.leaf ((some (.mul 119 1700))))
                        (.leaf ((some (.add 799 1703)))))))
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1668 1702))))
                        (.leaf ((some (.add 1669 1704)))))
                      (.branch 1
                        (.leaf ((some (.mul 1397 819))))
                        (.leaf ((some (.mul 1707 793))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 116 1708))))
                        (.leaf ((some (.add 1709 797)))))
                      (.branch 1
                        (.leaf ((some (.mul 119 1708))))
                        (.leaf ((some (.add 799 1711))))))))
                (.branch 8
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1676 1710))))
                        (.leaf ((some (.add 1677 1712)))))
                      (.branch 1
                        (.leaf ((some (.mul 1397 843))))
                        (.leaf ((some (.mul 109 1715))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1716 847))))
                        (.leaf ((some (.mul 112 1715)))))
                      (.branch 1
                        (.leaf ((some (.add 849 1718))))
                        (.leaf ((some (.add 1683 1717)))))))
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1684 1719))))
                        (.leaf ((some (.mul 1494 865)))))
                      (.branch 1
                        (.leaf ((some (.mul 158 1722))))
                        (.leaf ((some (.add 1723 879))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 161 1722))))
                        (.leaf ((some (.add 881 1725)))))
                      (.branch 1
                        (.leaf ((some (.add 1690 1724))))
                        (.leaf ((some (.add 1691 1726))))))))))
            (.branch 32
              (.branch 16
                (.branch 8
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 1407 12))))
                        (.leaf ((some (.mul 1729 875)))))
                      (.branch 1
                        (.leaf ((some (.mul 158 1730))))
                        (.leaf ((some (.add 1731 879))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 161 1730))))
                        (.leaf ((some (.add 881 1733)))))
                      (.branch 1
                        (.leaf ((some (.add 1698 1732))))
                        (.leaf ((some (.add 1699 1734)))))))
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 1501 865))))
                        (.leaf ((some (.mul 158 1737)))))
                      (.branch 1
                        (.leaf ((some (.add 1738 879))))
                        (.leaf ((some (.mul 161 1737))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 881 1740))))
                        (.leaf ((some (.add 1705 1739)))))
                      (.branch 1
                        (.leaf ((some (.add 1706 1741))))
                        (.leaf ((some (.mul 1398 901))))))))
                (.branch 8
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 1744 875))))
                        (.leaf ((some (.mul 158 1745)))))
                      (.branch 1
                        (.leaf ((some (.add 1746 879))))
                        (.leaf ((some (.mul 161 1745))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 881 1748))))
                        (.leaf ((some (.add 1713 1747)))))
                      (.branch 1
                        (.leaf ((some (.add 1714 1749))))
                        (.leaf ((some (.mul 1398 932)))))))
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 151 1752))))
                        (.leaf ((some (.add 1753 936)))))
                      (.branch 1
                        (.leaf ((some (.mul 154 1752))))
                        (.leaf ((some (.add 938 1755))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1720 1754))))
                        (.leaf ((some (.add 1721 1756)))))
                      (.branch 1
                        (.leaf ((some (.mul 1508 957))))
                        (.leaf ((some (.mul 207 1759)))))))))
              (.branch 16
                (.branch 8
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1760 973))))
                        (.leaf ((some (.mul 210 1759)))))
                      (.branch 1
                        (.leaf ((some (.add 975 1762))))
                        (.leaf ((some (.add 1727 1761))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1728 1763))))
                        (.leaf ((some (.mul 1408 12)))))
                      (.branch 1
                        (.leaf ((some (.mul 1766 969))))
                        (.leaf ((some (.mul 207 1767)))))))
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1768 973))))
                        (.leaf ((some (.mul 210 1767)))))
                      (.branch 1
                        (.leaf ((some (.add 975 1770))))
                        (.leaf ((some (.add 1735 1769))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1736 1771))))
                        (.leaf ((some (.mul 1515 957)))))
                      (.branch 1
                        (.leaf ((some (.mul 207 1774))))
                        (.leaf ((some (.add 1775 973))))))))
                (.branch 8
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 210 1774))))
                        (.leaf ((some (.add 975 1777)))))
                      (.branch 1
                        (.leaf ((some (.add 1742 1776))))
                        (.leaf ((some (.add 1743 1778))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 1399 911))))
                        (.leaf ((some (.mul 1781 969)))))
                      (.branch 1
                        (.leaf ((some (.mul 207 1782))))
                        (.leaf ((some (.add 1783 973)))))))
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 210 1782))))
                        (.leaf ((some (.add 975 1785)))))
                      (.branch 1
                        (.leaf ((some (.add 1750 1784))))
                        (.leaf ((some (.add 1751 1786))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 1399 1033))))
                        (.leaf ((some (.mul 200 1789)))))
                      (.branch 1
                        (.leaf ((some (.add 1790 1037))))
                        (.leaf ((some (.mul 203 1789))))))))))))
        (.branch 128
          (.branch 64
            (.branch 32
              (.branch 16
                (.branch 8
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1039 1792))))
                        (.leaf ((some (.add 1757 1791)))))
                      (.branch 1
                        (.leaf ((some (.add 1758 1793))))
                        (.leaf ((some (.mul 1522 1059))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 263 1796))))
                        (.leaf ((some (.add 1797 1077)))))
                      (.branch 1
                        (.leaf ((some (.mul 266 1796))))
                        (.leaf ((some (.add 1079 1799)))))))
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1764 1798))))
                        (.leaf ((some (.add 1765 1800)))))
                      (.branch 1
                        (.leaf ((some (.mul 1409 12))))
                        (.leaf ((some (.mul 1803 1073))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 263 1804))))
                        (.leaf ((some (.add 1805 1077)))))
                      (.branch 1
                        (.leaf ((some (.mul 266 1804))))
                        (.leaf ((some (.add 1079 1807))))))))
                (.branch 8
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1772 1806))))
                        (.leaf ((some (.add 1773 1808)))))
                      (.branch 1
                        (.leaf ((some (.mul 1529 1059))))
                        (.leaf ((some (.mul 263 1811))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1812 1077))))
                        (.leaf ((some (.mul 266 1811)))))
                      (.branch 1
                        (.leaf ((some (.add 1079 1814))))
                        (.leaf ((some (.add 1779 1813)))))))
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1780 1815))))
                        (.leaf ((some (.mul 1400 1099)))))
                      (.branch 1
                        (.leaf ((some (.mul 1818 1073))))
                        (.leaf ((some (.mul 263 1819))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1820 1077))))
                        (.leaf ((some (.mul 266 1819)))))
                      (.branch 1
                        (.leaf ((some (.add 1079 1822))))
                        (.leaf ((some (.add 1787 1821)))))))))
              (.branch 16
                (.branch 8
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1788 1823))))
                        (.leaf ((some (.mul 1400 1147)))))
                      (.branch 1
                        (.leaf ((some (.mul 256 1826))))
                        (.leaf ((some (.add 1827 1151))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 259 1826))))
                        (.leaf ((some (.add 1153 1829)))))
                      (.branch 1
                        (.leaf ((some (.add 1794 1828))))
                        (.leaf ((some (.add 1795 1830)))))))
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.input 22))))
                        (.leaf ((some (.add 1801 1833)))))
                      (.branch 1
                        (.leaf ((some (.input 23))))
                        (.leaf ((some (.add 1802 1835))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.input 24))))
                        (.leaf ((some (.add 1809 1837)))))
                      (.branch 1
                        (.leaf ((some (.input 25))))
                        (.leaf ((some (.add 1810 1839))))))))
                (.branch 8
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.input 26))))
                        (.leaf ((some (.add 1816 1841)))))
                      (.branch 1
                        (.leaf ((some (.input 27))))
                        (.leaf ((some (.add 1817 1843))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.input 28))))
                        (.leaf ((some (.add 1824 1845)))))
                      (.branch 1
                        (.leaf ((some (.input 29))))
                        (.leaf ((some (.add 1825 1847)))))))
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.input 30))))
                        (.leaf ((some (.add 1831 1849)))))
                      (.branch 1
                        (.leaf ((some (.input 31))))
                        (.leaf ((some (.add 1832 1851))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.neg 1539))))
                        (.leaf ((some (.mul 1537 1850)))))
                      (.branch 1
                        (.leaf ((some (.mul 1853 1852))))
                        (.leaf ((some (.neg 1855))))))))))
            (.branch 32
              (.branch 16
                (.branch 8
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1854 1856))))
                        (.leaf ((some (.mul 1537 1852)))))
                      (.branch 1
                        (.leaf ((some (.mul 1853 1850))))
                        (.leaf ((some (.add 1858 1859))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 1857 274))))
                        (.leaf ((some (.mul 1860 5)))))
                      (.branch 1
                        (.leaf ((some (.neg 1862))))
                        (.leaf ((some (.add 1861 1863)))))))
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 1857 5))))
                        (.leaf ((some (.mul 1860 274)))))
                      (.branch 1
                        (.leaf ((some (.add 1865 1866))))
                        (.leaf ((some (.pow 1834 2))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.pow 1836 2))))
                        (.leaf ((some (.add 1868 1869)))))
                      (.branch 1
                        (.leaf ((some (.mul 1870 1198))))
                        (.leaf ((some (.pow 1838 2))))))))
                (.branch 8
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.pow 1840 2))))
                        (.leaf ((some (.add 1872 1873)))))
                      (.branch 1
                        (.leaf ((some (.mul 1874 1204))))
                        (.leaf ((some (.add 1871 1875))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 1876 1209))))
                        (.leaf ((some (.add 1877 1864)))))
                      (.branch 1
                        (.leaf ((some (.neg 1867))))
                        (.leaf ((some (.neg 1864)))))))
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1877 1880))))
                        (.leaf ((some (.mul 1537 1834)))))
                      (.branch 1
                        (.leaf ((some (.mul 1853 1836))))
                        (.leaf ((some (.neg 1883))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1882 1884))))
                        (.leaf ((some (.mul 1537 1836)))))
                      (.branch 1
                        (.leaf ((some (.mul 1853 1834))))
                        (.leaf ((some (.add 1886 1887)))))))))
              (.branch 16
                (.branch 8
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 1885 12))))
                        (.leaf ((some (.mul 1888 5)))))
                      (.branch 1
                        (.leaf ((some (.neg 1890))))
                        (.leaf ((some (.add 1889 1891))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 1885 5))))
                        (.leaf ((some (.mul 1888 12)))))
                      (.branch 1
                        (.leaf ((some (.add 1893 1894))))
                        (.leaf ((some (.neg 1895)))))))
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 1537 1838))))
                        (.leaf ((some (.mul 1853 1840)))))
                      (.branch 1
                        (.leaf ((some (.neg 1898))))
                        (.leaf ((some (.add 1897 1899))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 1537 1840))))
                        (.leaf ((some (.mul 1853 1838)))))
                      (.branch 1
                        (.leaf ((some (.add 1901 1902))))
                        (.leaf ((some (.mul 1900 12))))))))
                (.branch 8
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 1903 5))))
                        (.leaf ((some (.neg 1905)))))
                      (.branch 1
                        (.leaf ((some (.add 1904 1906))))
                        (.leaf ((some (.mul 1900 5))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 1903 12))))
                        (.leaf ((some (.add 1908 1909)))))
                      (.branch 1
                        (.leaf ((some (.neg 1910))))
                        (.leaf ((some (.neg 1907)))))))
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.neg 1543))))
                        (.leaf ((some (.mul 1541 1834)))))
                      (.branch 1
                        (.leaf ((some (.mul 1913 1836))))
                        (.leaf ((some (.neg 1915))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1914 1916))))
                        (.leaf ((some (.mul 1541 1836)))))
                      (.branch 1
                        (.leaf ((some (.mul 1913 1834))))
                        (.leaf ((some (.add 1918 1919)))))))))))
          (.branch 64
            (.branch 32
              (.branch 16
                (.branch 8
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 1537 1842))))
                        (.leaf ((some (.mul 1853 1844)))))
                      (.branch 1
                        (.leaf ((some (.neg 1922))))
                        (.leaf ((some (.add 1921 1923))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 1537 1844))))
                        (.leaf ((some (.mul 1853 1842)))))
                      (.branch 1
                        (.leaf ((some (.add 1925 1926))))
                        (.leaf ((some (.add 1917 1924)))))))
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1920 1927))))
                        (.leaf ((some (.mul 1928 12)))))
                      (.branch 1
                        (.leaf ((some (.mul 1929 5))))
                        (.leaf ((some (.neg 1931))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1930 1932))))
                        (.leaf ((some (.mul 1928 5)))))
                      (.branch 1
                        (.leaf ((some (.mul 1929 12))))
                        (.leaf ((some (.add 1934 1935))))))))
                (.branch 8
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.neg 1936))))
                        (.leaf ((some (.mul 1541 1838)))))
                      (.branch 1
                        (.leaf ((some (.mul 1913 1840))))
                        (.leaf ((some (.neg 1939))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1938 1940))))
                        (.leaf ((some (.mul 1541 1840)))))
                      (.branch 1
                        (.leaf ((some (.mul 1913 1838))))
                        (.leaf ((some (.add 1942 1943)))))))
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 1537 1846))))
                        (.leaf ((some (.mul 1853 1848)))))
                      (.branch 1
                        (.leaf ((some (.neg 1946))))
                        (.leaf ((some (.add 1945 1947))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 1537 1848))))
                        (.leaf ((some (.mul 1853 1846)))))
                      (.branch 1
                        (.leaf ((some (.add 1949 1950))))
                        (.leaf ((some (.add 1941 1948)))))))))
              (.branch 16
                (.branch 8
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1944 1951))))
                        (.leaf ((some (.mul 1952 12)))))
                      (.branch 1
                        (.leaf ((some (.mul 1953 5))))
                        (.leaf ((some (.neg 1955))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1954 1956))))
                        (.leaf ((some (.mul 1952 5)))))
                      (.branch 1
                        (.leaf ((some (.mul 1953 12))))
                        (.leaf ((some (.add 1958 1959)))))))
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.neg 1960))))
                        (.leaf ((some (.neg 1957)))))
                      (.branch 1
                        (.leaf ((some (.pow 1892 2))))
                        (.leaf ((some (.mul 1892 1896))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.pow 1896 2))))
                        (.leaf ((some (.mul 1963 1198)))))
                      (.branch 1
                        (.leaf ((some (.mul 1964 1198))))
                        (.leaf ((some (.mul 1965 1198))))))))
                (.branch 8
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.pow 1911 2))))
                        (.leaf ((some (.mul 1911 1912)))))
                      (.branch 1
                        (.leaf ((some (.pow 1912 2))))
                        (.leaf ((some (.mul 1969 1204))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 1970 1204))))
                        (.leaf ((some (.mul 1971 1204)))))
                      (.branch 1
                        (.leaf ((some (.add 1966 1972))))
                        (.leaf ((some (.add 1967 1973)))))))
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1968 1974))))
                        (.leaf ((some (.pow 1933 2)))))
                      (.branch 1
                        (.leaf ((some (.mul 1933 1937))))
                        (.leaf ((some (.pow 1937 2))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 1978 1198))))
                        (.leaf ((some (.mul 1979 1198)))))
                      (.branch 1
                        (.leaf ((some (.mul 1980 1198))))
                        (.leaf ((some (.pow 1961 2))))))))))
            (.branch 32
              (.branch 16
                (.branch 8
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 1961 1962))))
                        (.leaf ((some (.pow 1962 2)))))
                      (.branch 1
                        (.leaf ((some (.mul 1984 1204))))
                        (.leaf ((some (.mul 1985 1204))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 1986 1204))))
                        (.leaf ((some (.add 1981 1987)))))
                      (.branch 1
                        (.leaf ((some (.add 1982 1988))))
                        (.leaf ((some (.add 1983 1989)))))))
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.integer 50))))
                        (.leaf ((some (.inv 1993 9)))))
                      (.branch 1
                        (.leaf ((some (.mul 943 1994))))
                        (.leaf ((some (.mul 1975 1995))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 1976 1995))))
                        (.leaf ((some (.mul 1977 1995)))))
                      (.branch 1
                        (.leaf ((some (.add 1878 1996))))
                        (.leaf ((some (.add 1879 1997))))))))
                (.branch 8
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1881 1998))))
                        (.leaf ((some (.integer 51)))))
                      (.branch 1
                        (.leaf ((some (.integer 2000))))
                        (.leaf ((some (.inv 2003 10))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 2002 2004))))
                        (.leaf ((some (.mul 1990 2005)))))
                      (.branch 1
                        (.leaf ((some (.mul 1991 2005))))
                        (.leaf ((some (.mul 1992 2005)))))))
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1999 2006))))
                        (.leaf ((some (.add 2000 2007)))))
                      (.branch 1
                        (.leaf ((some (.add 2001 2008))))
                        (.leaf ((some (.mul 943 1208))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 1341 2012))))
                        (.leaf ((some (.mul 1342 2012)))))
                      (.branch 1
                        (.leaf ((some (.mul 1343 2012))))
                        (.leaf ((some (.mul 745 1208)))))))))
              (.branch 16
                (.branch 8
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 2009 2016))))
                        (.leaf ((some (.mul 2010 2016)))))
                      (.branch 1
                        (.leaf ((some (.mul 2011 2016))))
                        (.leaf ((some (.add 2013 2017))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 2014 2018))))
                        (.leaf ((some (.add 2015 2019)))))
                      (.branch 1
                        (.leaf ((some (.inv 276 11))))
                        (.leaf ((some (.mul 274 2023)))))))
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.neg 2024))))
                        (.leaf ((some (.add 2020 2025)))))
                      (.branch 1
                        (.leaf ((some (.add 2022 2025))))
                        (.leaf ((some (.mul 2026 2027))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.pow 2021 2))))
                        (.leaf ((some (.neg 2029)))))
                      (.branch 1
                        (.leaf ((some (.add 2028 2030))))
                        (.leaf ((some (.inv 631 12))))))))
                (.branch 8
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 276 2032))))
                        (.leaf ((some (.mul 1341 2033)))))
                      (.branch 1
                        (.leaf ((some (.mul 1342 2033))))
                        (.leaf ((some (.mul 1343 2033))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 943 2032))))
                        (.leaf ((some (.mul 2009 2037)))))
                      (.branch 1
                        (.leaf ((some (.mul 2010 2037))))
                        (.leaf ((some (.mul 2011 2037)))))))
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 2034 2038))))
                        (.leaf ((some (.add 2035 2039)))))
                      (.branch 1
                        (.leaf ((some (.add 2036 2040))))
                        (.leaf ((some (.add 2041 2025))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 2043 2025))))
                        (.leaf ((some (.mul 2044 2045)))))
                      (.branch 1
                        (.leaf ((some (.pow 2042 2))))
                        (.branch 1
                          (.leaf ((some (.neg 2047))))
                          (.leaf ((some (.add 2046 2048))))))))))))))))

def graph : Annotated.Graph := ⟨2050, graphTable.get none⟩

theorem graph_size : graph.size = 2050 := by decide

def outputs : List ℕ := [2026, 2027, 2031, 2044, 2045, 2049]

def qBox : RE := ⟨323106251666068865, 172938225691028⟩
def tBox : RE := ⟨501071215117181764, 126821365506754⟩
def noiseBox : RE := ⟨0, 1152922⟩

def makeInputs (x y : RE) (i : ℕ) : RE :=
  if i = 0 then qBox else if i = 1 then tBox else
  if i = 2 then x else if i = 3 then y else
  if i < 32 then noiseBox else RE.ofInt 60 0

def xBoxes : Array RE := #[
  ⟨(-1116892707587883008), 36028797018963968⟩,
  ⟨(-1044835113549955072), 36028797018963968⟩,
  ⟨(-936748722493063168), 72057594037927936⟩,
  ⟨(-720575940379279360), 144115188075855872⟩,
  ⟨(-432345564227567616), 144115188075855872⟩,
  ⟨(-144115188075855872), 144115188075855872⟩,
  ⟨72057594037927936, 72057594037927936⟩,
  ⟨216172782113783808, 72057594037927936⟩,
  ⟨360287970189639680, 72057594037927936⟩,
  ⟨468374361246531584, 36028797018963968⟩,
  ⟨540431955284459520, 36028797018963968⟩,
  ⟨612489549322387456, 36028797018963968⟩,
  ⟨684547143360315392, 36028797018963968⟩,
  ⟨756604737398243328, 36028797018963968⟩,
  ⟨810647932926689280, 18014398509481984⟩,
  ⟨846676729945653248, 18014398509481984⟩,
  ⟨882705526964617216, 18014398509481984⟩,
  ⟨909727124728840192, 9007199254740992⟩,
  ⟨927741523238322176, 9007199254740992⟩,
  ⟨945755921747804160, 9007199254740992⟩,
  ⟨963770320257286144, 9007199254740992⟩,
  ⟨981784718766768128, 9007199254740992⟩,
  ⟨999799117276250112, 9007199254740992⟩,
  ⟨1017813515785732096, 9007199254740992⟩,
  ⟨1017813515785732096, 9007199254740992⟩,
  ⟨1035827914295214080, 9007199254740992⟩,
  ⟨1035827914295214080, 9007199254740992⟩,
  ⟨1053842312804696064, 9007199254740992⟩,
  ⟨1053842312804696064, 9007199254740992⟩,
  ⟨1071856711314178048, 9007199254740992⟩,
  ⟨1071856711314178048, 9007199254740992⟩,
  ⟨1089871109823660032, 9007199254740992⟩,
  ⟨1089871109823660032, 9007199254740992⟩,
  ⟨1107885508333142016, 9007199254740992⟩,
  ⟨1103381908705771520, 4503599627370496⟩,
  ⟨1112389107960512512, 4503599627370496⟩,
  ⟨1125899906842624000, 9007199254740992⟩,
  ⟨1121396307215253504, 4503599627370496⟩,
  ⟨1130403506469994496, 4503599627370496⟩,
  ⟨1143914305352105984, 9007199254740992⟩,
  ⟨1139410705724735488, 4503599627370496⟩,
  ⟨1148417904979476480, 4503599627370496⟩
]

def yBoxes : Array RE := #[
  ⟨735563919939168370, 5764607523034236⟩,
  ⟨735563919939168370, 5764607523034236⟩,
  ⟨735563919939168370, 5764607523034236⟩,
  ⟨735563919939168370, 5764607523034236⟩,
  ⟨735563919939168370, 5764607523034236⟩,
  ⟨735563919939168370, 5764607523034236⟩,
  ⟨735563919939168370, 5764607523034236⟩,
  ⟨735563919939168370, 5764607523034236⟩,
  ⟨735563919939168370, 5764607523034236⟩,
  ⟨735563919939168370, 5764607523034236⟩,
  ⟨735563919939168370, 5764607523034236⟩,
  ⟨735563919939168370, 5764607523034236⟩,
  ⟨735563919939168370, 5764607523034236⟩,
  ⟨735563919939168370, 5764607523034236⟩,
  ⟨735563919939168370, 5764607523034236⟩,
  ⟨735563919939168370, 5764607523034236⟩,
  ⟨735563919939168370, 5764607523034236⟩,
  ⟨735563919939168370, 5764607523034236⟩,
  ⟨735563919939168370, 5764607523034236⟩,
  ⟨735563919939168370, 5764607523034236⟩,
  ⟨735563919939168370, 5764607523034236⟩,
  ⟨735563919939168370, 5764607523034236⟩,
  ⟨735563919939168370, 5764607523034236⟩,
  ⟨732681616177651253, 2882303761517118⟩,
  ⟨738446223700685488, 2882303761517118⟩,
  ⟨732681616177651253, 2882303761517118⟩,
  ⟨738446223700685488, 2882303761517118⟩,
  ⟨732681616177651253, 2882303761517118⟩,
  ⟨738446223700685488, 2882303761517118⟩,
  ⟨732681616177651253, 2882303761517118⟩,
  ⟨738446223700685488, 2882303761517118⟩,
  ⟨732681616177651253, 2882303761517118⟩,
  ⟨738446223700685488, 2882303761517118⟩,
  ⟨732681616177651253, 2882303761517118⟩,
  ⟨738446223700685488, 2882303761517118⟩,
  ⟨738446223700685488, 2882303761517118⟩,
  ⟨732681616177651253, 2882303761517118⟩,
  ⟨738446223700685488, 2882303761517118⟩,
  ⟨738446223700685488, 2882303761517118⟩,
  ⟨732681616177651253, 2882303761517118⟩,
  ⟨738446223700685488, 2882303761517118⟩,
  ⟨738446223700685488, 2882303761517118⟩
]

def xRanges : Array (ℚ × ℚ) := #[
  ((-1), ((-15) / 16)),
  (((-15) / 16), ((-7) / 8)),
  (((-7) / 8), ((-3) / 4)),
  (((-3) / 4), ((-1) / 2)),
  (((-1) / 2), ((-1) / 4)),
  (((-1) / 4), 0),
  (0, (1 / 8)),
  ((1 / 8), (1 / 4)),
  ((1 / 4), (3 / 8)),
  ((3 / 8), (7 / 16)),
  ((7 / 16), (1 / 2)),
  ((1 / 2), (9 / 16)),
  ((9 / 16), (5 / 8)),
  ((5 / 8), (11 / 16)),
  ((11 / 16), (23 / 32)),
  ((23 / 32), (3 / 4)),
  ((3 / 4), (25 / 32)),
  ((25 / 32), (51 / 64)),
  ((51 / 64), (13 / 16)),
  ((13 / 16), (53 / 64)),
  ((53 / 64), (27 / 32)),
  ((27 / 32), (55 / 64)),
  ((55 / 64), (7 / 8)),
  ((7 / 8), (57 / 64)),
  ((7 / 8), (57 / 64)),
  ((57 / 64), (29 / 32)),
  ((57 / 64), (29 / 32)),
  ((29 / 32), (59 / 64)),
  ((29 / 32), (59 / 64)),
  ((59 / 64), (15 / 16)),
  ((59 / 64), (15 / 16)),
  ((15 / 16), (61 / 64)),
  ((15 / 16), (61 / 64)),
  ((61 / 64), (31 / 32)),
  ((61 / 64), (123 / 128)),
  ((123 / 128), (31 / 32)),
  ((31 / 32), (63 / 64)),
  ((31 / 32), (125 / 128)),
  ((125 / 128), (63 / 64)),
  ((63 / 64), 1),
  ((63 / 64), (127 / 128)),
  ((127 / 128), 1)
]

def yRanges : Array (ℚ × ℚ) := #[
  ((633 / 1000), (643 / 1000)),
  ((633 / 1000), (643 / 1000)),
  ((633 / 1000), (643 / 1000)),
  ((633 / 1000), (643 / 1000)),
  ((633 / 1000), (643 / 1000)),
  ((633 / 1000), (643 / 1000)),
  ((633 / 1000), (643 / 1000)),
  ((633 / 1000), (643 / 1000)),
  ((633 / 1000), (643 / 1000)),
  ((633 / 1000), (643 / 1000)),
  ((633 / 1000), (643 / 1000)),
  ((633 / 1000), (643 / 1000)),
  ((633 / 1000), (643 / 1000)),
  ((633 / 1000), (643 / 1000)),
  ((633 / 1000), (643 / 1000)),
  ((633 / 1000), (643 / 1000)),
  ((633 / 1000), (643 / 1000)),
  ((633 / 1000), (643 / 1000)),
  ((633 / 1000), (643 / 1000)),
  ((633 / 1000), (643 / 1000)),
  ((633 / 1000), (643 / 1000)),
  ((633 / 1000), (643 / 1000)),
  ((633 / 1000), (643 / 1000)),
  ((633 / 1000), (319 / 500)),
  ((319 / 500), (643 / 1000)),
  ((633 / 1000), (319 / 500)),
  ((319 / 500), (643 / 1000)),
  ((633 / 1000), (319 / 500)),
  ((319 / 500), (643 / 1000)),
  ((633 / 1000), (319 / 500)),
  ((319 / 500), (643 / 1000)),
  ((633 / 1000), (319 / 500)),
  ((319 / 500), (643 / 1000)),
  ((633 / 1000), (319 / 500)),
  ((319 / 500), (643 / 1000)),
  ((319 / 500), (643 / 1000)),
  ((633 / 1000), (319 / 500)),
  ((319 / 500), (643 / 1000)),
  ((319 / 500), (643 / 1000)),
  ((633 / 1000), (319 / 500)),
  ((319 / 500), (643 / 1000)),
  ((319 / 500), (643 / 1000))
]

def allWitnesses : Array (Array RE) := #[
  #[⟨969749543262931155, 78000390521198⟩, ⟨1152921504606846976, 0⟩, ⟨0, 0⟩, ⟨576460752303423488, 0⟩, ⟨46116860184273879, 1⟩, ⟨288230376151711744, 0⟩, ⟨288230376151711, 1⟩, ⟨920887854017362537, 3608550134487535⟩, ⟨693655234249053588, 4790665197041040⟩, ⟨23058430092136939, 1⟩, ⟨576460752303423, 1⟩, ⟨384307168202282325, 1⟩, ⟨115292150460684697, 1⟩],
  #[⟨969749543262931155, 78000390521198⟩, ⟨1152921504606846976, 0⟩, ⟨0, 0⟩, ⟨576460752303423488, 0⟩, ⟨46116860184273879, 1⟩, ⟨288230376151711744, 0⟩, ⟨288230376151711, 1⟩, ⟨920887854017362537, 3608550134487535⟩, ⟨693655234249053588, 4790665197041040⟩, ⟨23058430092136939, 1⟩, ⟨576460752303423, 1⟩, ⟨384307168202282325, 1⟩, ⟨115292150460684697, 1⟩],
  #[⟨969749543262931155, 78000390521198⟩, ⟨1152921504606846976, 0⟩, ⟨0, 0⟩, ⟨576460752303423488, 0⟩, ⟨46116860184273879, 1⟩, ⟨288230376151711744, 0⟩, ⟨288230376151711, 1⟩, ⟨920887854017362537, 3608550134487535⟩, ⟨693655234249053588, 4790665197041040⟩, ⟨23058430092136939, 1⟩, ⟨576460752303423, 1⟩, ⟨384307168202282325, 1⟩, ⟨115292150460684697, 1⟩],
  #[⟨969749543262931155, 78000390521198⟩, ⟨1152921504606846976, 0⟩, ⟨0, 0⟩, ⟨576460752303423488, 0⟩, ⟨46116860184273879, 1⟩, ⟨288230376151711744, 0⟩, ⟨288230376151711, 1⟩, ⟨920887854017362537, 3608550134487535⟩, ⟨693655234249053588, 4790665197041040⟩, ⟨23058430092136939, 1⟩, ⟨576460752303423, 1⟩, ⟨384307168202282325, 1⟩, ⟨115292150460684697, 1⟩],
  #[⟨969749543262931155, 78000390521198⟩, ⟨1152921504606846976, 0⟩, ⟨0, 0⟩, ⟨576460752303423488, 0⟩, ⟨46116860184273879, 1⟩, ⟨288230376151711744, 0⟩, ⟨288230376151711, 1⟩, ⟨920887854017362537, 3608550134487535⟩, ⟨693655234249053588, 4790665197041040⟩, ⟨23058430092136939, 1⟩, ⟨576460752303423, 1⟩, ⟨384307168202282325, 1⟩, ⟨115292150460684697, 1⟩],
  #[⟨969749543262931155, 78000390521198⟩, ⟨1152921504606846976, 0⟩, ⟨0, 0⟩, ⟨576460752303423488, 0⟩, ⟨46116860184273879, 1⟩, ⟨288230376151711744, 0⟩, ⟨288230376151711, 1⟩, ⟨920887854017362537, 3608550134487535⟩, ⟨693655234249053588, 4790665197041040⟩, ⟨23058430092136939, 1⟩, ⟨576460752303423, 1⟩, ⟨384307168202282325, 1⟩, ⟨115292150460684697, 1⟩],
  #[⟨969749543262931155, 78000390521198⟩, ⟨1152921504606846976, 0⟩, ⟨0, 0⟩, ⟨576460752303423488, 0⟩, ⟨46116860184273879, 1⟩, ⟨288230376151711744, 0⟩, ⟨288230376151711, 1⟩, ⟨920887854017362537, 3608550134487535⟩, ⟨693655234249053588, 4790665197041040⟩, ⟨23058430092136939, 1⟩, ⟨576460752303423, 1⟩, ⟨384307168202282325, 1⟩, ⟨115292150460684697, 1⟩],
  #[⟨969749543262931155, 78000390521198⟩, ⟨1152921504606846976, 0⟩, ⟨0, 0⟩, ⟨576460752303423488, 0⟩, ⟨46116860184273879, 1⟩, ⟨288230376151711744, 0⟩, ⟨288230376151711, 1⟩, ⟨920887854017362537, 3608550134487535⟩, ⟨693655234249053588, 4790665197041040⟩, ⟨23058430092136939, 1⟩, ⟨576460752303423, 1⟩, ⟨384307168202282325, 1⟩, ⟨115292150460684697, 1⟩],
  #[⟨969749543262931155, 78000390521198⟩, ⟨1152921504606846976, 0⟩, ⟨0, 0⟩, ⟨576460752303423488, 0⟩, ⟨46116860184273879, 1⟩, ⟨288230376151711744, 0⟩, ⟨288230376151711, 1⟩, ⟨920887854017362537, 3608550134487535⟩, ⟨693655234249053588, 4790665197041040⟩, ⟨23058430092136939, 1⟩, ⟨576460752303423, 1⟩, ⟨384307168202282325, 1⟩, ⟨115292150460684697, 1⟩],
  #[⟨969749543262931155, 78000390521198⟩, ⟨1152921504606846976, 0⟩, ⟨0, 0⟩, ⟨576460752303423488, 0⟩, ⟨46116860184273879, 1⟩, ⟨288230376151711744, 0⟩, ⟨288230376151711, 1⟩, ⟨920887854017362537, 3608550134487535⟩, ⟨693655234249053588, 4790665197041040⟩, ⟨23058430092136939, 1⟩, ⟨576460752303423, 1⟩, ⟨384307168202282325, 1⟩, ⟨115292150460684697, 1⟩],
  #[⟨969749543262931155, 78000390521198⟩, ⟨1152921504606846976, 0⟩, ⟨0, 0⟩, ⟨576460752303423488, 0⟩, ⟨46116860184273879, 1⟩, ⟨288230376151711744, 0⟩, ⟨288230376151711, 1⟩, ⟨920887854017362537, 3608550134487535⟩, ⟨693655234249053588, 4790665197041040⟩, ⟨23058430092136939, 1⟩, ⟨576460752303423, 1⟩, ⟨384307168202282325, 1⟩, ⟨115292150460684697, 1⟩],
  #[⟨969749543262931155, 78000390521198⟩, ⟨1152921504606846976, 0⟩, ⟨0, 0⟩, ⟨576460752303423488, 0⟩, ⟨46116860184273879, 1⟩, ⟨288230376151711744, 0⟩, ⟨288230376151711, 1⟩, ⟨920887854017362537, 3608550134487535⟩, ⟨693655234249053588, 4790665197041040⟩, ⟨23058430092136939, 1⟩, ⟨576460752303423, 1⟩, ⟨384307168202282325, 1⟩, ⟨115292150460684697, 1⟩],
  #[⟨969749543262931155, 78000390521198⟩, ⟨1152921504606846976, 0⟩, ⟨0, 0⟩, ⟨576460752303423488, 0⟩, ⟨46116860184273879, 1⟩, ⟨288230376151711744, 0⟩, ⟨288230376151711, 1⟩, ⟨920887854017362537, 3608550134487535⟩, ⟨693655234249053588, 4790665197041040⟩, ⟨23058430092136939, 1⟩, ⟨576460752303423, 1⟩, ⟨384307168202282325, 1⟩, ⟨115292150460684697, 1⟩],
  #[⟨969749543262931155, 78000390521198⟩, ⟨1152921504606846976, 0⟩, ⟨0, 0⟩, ⟨576460752303423488, 0⟩, ⟨46116860184273879, 1⟩, ⟨288230376151711744, 0⟩, ⟨288230376151711, 1⟩, ⟨920887854017362537, 3608550134487535⟩, ⟨693655234249053588, 4790665197041040⟩, ⟨23058430092136939, 1⟩, ⟨576460752303423, 1⟩, ⟨384307168202282325, 1⟩, ⟨115292150460684697, 1⟩],
  #[⟨969749543262931155, 78000390521198⟩, ⟨1152921504606846976, 0⟩, ⟨0, 0⟩, ⟨576460752303423488, 0⟩, ⟨46116860184273879, 1⟩, ⟨288230376151711744, 0⟩, ⟨288230376151711, 1⟩, ⟨920887854017362537, 3608550134487535⟩, ⟨693655234249053588, 4790665197041040⟩, ⟨23058430092136939, 1⟩, ⟨576460752303423, 1⟩, ⟨384307168202282325, 1⟩, ⟨115292150460684697, 1⟩],
  #[⟨969749543262931155, 78000390521198⟩, ⟨1152921504606846976, 0⟩, ⟨0, 0⟩, ⟨576460752303423488, 0⟩, ⟨46116860184273879, 1⟩, ⟨288230376151711744, 0⟩, ⟨288230376151711, 1⟩, ⟨920887854017362537, 3608550134487535⟩, ⟨693655234249053588, 4790665197041040⟩, ⟨23058430092136939, 1⟩, ⟨576460752303423, 1⟩, ⟨384307168202282325, 1⟩, ⟨115292150460684697, 1⟩],
  #[⟨969749543262931155, 78000390521198⟩, ⟨1152921504606846976, 0⟩, ⟨0, 0⟩, ⟨576460752303423488, 0⟩, ⟨46116860184273879, 1⟩, ⟨288230376151711744, 0⟩, ⟨288230376151711, 1⟩, ⟨920887854017362537, 3608550134487535⟩, ⟨693655234249053588, 4790665197041040⟩, ⟨23058430092136939, 1⟩, ⟨576460752303423, 1⟩, ⟨384307168202282325, 1⟩, ⟨115292150460684697, 1⟩],
  #[⟨969749543262931155, 78000390521198⟩, ⟨1152921504606846976, 0⟩, ⟨0, 0⟩, ⟨576460752303423488, 0⟩, ⟨46116860184273879, 1⟩, ⟨288230376151711744, 0⟩, ⟨288230376151711, 1⟩, ⟨920887854017362537, 3608550134487535⟩, ⟨693655234249053588, 4790665197041040⟩, ⟨23058430092136939, 1⟩, ⟨576460752303423, 1⟩, ⟨384307168202282325, 1⟩, ⟨115292150460684697, 1⟩],
  #[⟨969749543262931155, 78000390521198⟩, ⟨1152921504606846976, 0⟩, ⟨0, 0⟩, ⟨576460752303423488, 0⟩, ⟨46116860184273879, 1⟩, ⟨288230376151711744, 0⟩, ⟨288230376151711, 1⟩, ⟨920887854017362537, 3608550134487535⟩, ⟨693655234249053588, 4790665197041040⟩, ⟨23058430092136939, 1⟩, ⟨576460752303423, 1⟩, ⟨384307168202282325, 1⟩, ⟨115292150460684697, 1⟩],
  #[⟨969749543262931155, 78000390521198⟩, ⟨1152921504606846976, 0⟩, ⟨0, 0⟩, ⟨576460752303423488, 0⟩, ⟨46116860184273879, 1⟩, ⟨288230376151711744, 0⟩, ⟨288230376151711, 1⟩, ⟨920887854017362537, 3608550134487535⟩, ⟨693655234249053588, 4790665197041040⟩, ⟨23058430092136939, 1⟩, ⟨576460752303423, 1⟩, ⟨384307168202282325, 1⟩, ⟨115292150460684697, 1⟩],
  #[⟨969749543262931155, 78000390521198⟩, ⟨1152921504606846976, 0⟩, ⟨0, 0⟩, ⟨576460752303423488, 0⟩, ⟨46116860184273879, 1⟩, ⟨288230376151711744, 0⟩, ⟨288230376151711, 1⟩, ⟨920887854017362537, 3608550134487535⟩, ⟨693655234249053588, 4790665197041040⟩, ⟨23058430092136939, 1⟩, ⟨576460752303423, 1⟩, ⟨384307168202282325, 1⟩, ⟨115292150460684697, 1⟩],
  #[⟨969749543262931155, 78000390521198⟩, ⟨1152921504606846976, 0⟩, ⟨0, 0⟩, ⟨576460752303423488, 0⟩, ⟨46116860184273879, 1⟩, ⟨288230376151711744, 0⟩, ⟨288230376151711, 1⟩, ⟨920887854017362537, 3608550134487535⟩, ⟨693655234249053588, 4790665197041040⟩, ⟨23058430092136939, 1⟩, ⟨576460752303423, 1⟩, ⟨384307168202282325, 1⟩, ⟨115292150460684697, 1⟩],
  #[⟨969749543262931155, 78000390521198⟩, ⟨1152921504606846976, 0⟩, ⟨0, 0⟩, ⟨576460752303423488, 0⟩, ⟨46116860184273879, 1⟩, ⟨288230376151711744, 0⟩, ⟨288230376151711, 1⟩, ⟨920887854017362537, 3608550134487535⟩, ⟨693655234249053588, 4790665197041040⟩, ⟨23058430092136939, 1⟩, ⟨576460752303423, 1⟩, ⟨384307168202282325, 1⟩, ⟨115292150460684697, 1⟩],
  #[⟨969749543262931155, 78000390521198⟩, ⟨1152921504606846976, 0⟩, ⟨0, 0⟩, ⟨576460752303423488, 0⟩, ⟨46116860184273879, 1⟩, ⟨288230376151711744, 0⟩, ⟨288230376151711, 1⟩, ⟨919087114012512536, 1807810129637532⟩, ⟨696058838319563355, 2387061126531272⟩, ⟨23058430092136939, 1⟩, ⟨576460752303423, 1⟩, ⟨384307168202282325, 1⟩, ⟨115292150460684697, 1⟩],
  #[⟨969749543262931155, 78000390521198⟩, ⟨1152921504606846976, 0⟩, ⟨0, 0⟩, ⟨576460752303423488, 0⟩, ⟨46116860184273879, 1⟩, ⟨288230376151711744, 0⟩, ⟨288230376151711, 1⟩, ⟨922695664147000069, 1800740004850003⟩, ⟨691268173122522317, 2403604070509768⟩, ⟨23058430092136939, 1⟩, ⟨576460752303423, 1⟩, ⟨384307168202282325, 1⟩, ⟨115292150460684697, 1⟩],
  #[⟨969749543262931155, 78000390521198⟩, ⟨1152921504606846976, 0⟩, ⟨0, 0⟩, ⟨576460752303423488, 0⟩, ⟨46116860184273879, 1⟩, ⟨288230376151711744, 0⟩, ⟨288230376151711, 1⟩, ⟨919087114012512536, 1807810129637532⟩, ⟨696058838319563355, 2387061126531272⟩, ⟨23058430092136939, 1⟩, ⟨576460752303423, 1⟩, ⟨384307168202282325, 1⟩, ⟨115292150460684697, 1⟩],
  #[⟨969749543262931155, 78000390521198⟩, ⟨1152921504606846976, 0⟩, ⟨0, 0⟩, ⟨576460752303423488, 0⟩, ⟨46116860184273879, 1⟩, ⟨288230376151711744, 0⟩, ⟨288230376151711, 1⟩, ⟨922695664147000069, 1800740004850003⟩, ⟨691268173122522317, 2403604070509768⟩, ⟨23058430092136939, 1⟩, ⟨576460752303423, 1⟩, ⟨384307168202282325, 1⟩, ⟨115292150460684697, 1⟩],
  #[⟨969749543262931155, 78000390521198⟩, ⟨1152921504606846976, 0⟩, ⟨0, 0⟩, ⟨576460752303423488, 0⟩, ⟨46116860184273879, 1⟩, ⟨288230376151711744, 0⟩, ⟨288230376151711, 1⟩, ⟨919087114012512536, 1807810129637532⟩, ⟨696058838319563355, 2387061126531272⟩, ⟨23058430092136939, 1⟩, ⟨576460752303423, 1⟩, ⟨384307168202282325, 1⟩, ⟨115292150460684697, 1⟩],
  #[⟨969749543262931155, 78000390521198⟩, ⟨1152921504606846976, 0⟩, ⟨0, 0⟩, ⟨576460752303423488, 0⟩, ⟨46116860184273879, 1⟩, ⟨288230376151711744, 0⟩, ⟨288230376151711, 1⟩, ⟨922695664147000069, 1800740004850003⟩, ⟨691268173122522317, 2403604070509768⟩, ⟨23058430092136939, 1⟩, ⟨576460752303423, 1⟩, ⟨384307168202282325, 1⟩, ⟨115292150460684697, 1⟩],
  #[⟨969749543262931155, 78000390521198⟩, ⟨1152921504606846976, 0⟩, ⟨0, 0⟩, ⟨576460752303423488, 0⟩, ⟨46116860184273879, 1⟩, ⟨288230376151711744, 0⟩, ⟨288230376151711, 1⟩, ⟨919087114012512536, 1807810129637532⟩, ⟨696058838319563355, 2387061126531272⟩, ⟨23058430092136939, 1⟩, ⟨576460752303423, 1⟩, ⟨384307168202282325, 1⟩, ⟨115292150460684697, 1⟩],
  #[⟨969749543262931155, 78000390521198⟩, ⟨1152921504606846976, 0⟩, ⟨0, 0⟩, ⟨576460752303423488, 0⟩, ⟨46116860184273879, 1⟩, ⟨288230376151711744, 0⟩, ⟨288230376151711, 1⟩, ⟨922695664147000069, 1800740004850003⟩, ⟨691268173122522317, 2403604070509768⟩, ⟨23058430092136939, 1⟩, ⟨576460752303423, 1⟩, ⟨384307168202282325, 1⟩, ⟨115292150460684697, 1⟩],
  #[⟨969749543262931155, 78000390521198⟩, ⟨1152921504606846976, 0⟩, ⟨0, 0⟩, ⟨576460752303423488, 0⟩, ⟨46116860184273879, 1⟩, ⟨288230376151711744, 0⟩, ⟨288230376151711, 1⟩, ⟨919087114012512536, 1807810129637532⟩, ⟨696058838319563355, 2387061126531272⟩, ⟨23058430092136939, 1⟩, ⟨576460752303423, 1⟩, ⟨384307168202282325, 1⟩, ⟨115292150460684697, 1⟩],
  #[⟨969749543262931155, 78000390521198⟩, ⟨1152921504606846976, 0⟩, ⟨0, 0⟩, ⟨576460752303423488, 0⟩, ⟨46116860184273879, 1⟩, ⟨288230376151711744, 0⟩, ⟨288230376151711, 1⟩, ⟨922695664147000069, 1800740004850003⟩, ⟨691268173122522317, 2403604070509768⟩, ⟨23058430092136939, 1⟩, ⟨576460752303423, 1⟩, ⟨384307168202282325, 1⟩, ⟨115292150460684697, 1⟩],
  #[⟨969749543262931155, 78000390521198⟩, ⟨1152921504606846976, 0⟩, ⟨0, 0⟩, ⟨576460752303423488, 0⟩, ⟨46116860184273879, 1⟩, ⟨288230376151711744, 0⟩, ⟨288230376151711, 1⟩, ⟨919087114012512536, 1807810129637532⟩, ⟨696058838319563355, 2387061126531272⟩, ⟨23058430092136939, 1⟩, ⟨576460752303423, 1⟩, ⟨384307168202282325, 1⟩, ⟨115292150460684697, 1⟩],
  #[⟨969749543262931155, 78000390521198⟩, ⟨1152921504606846976, 0⟩, ⟨0, 0⟩, ⟨576460752303423488, 0⟩, ⟨46116860184273879, 1⟩, ⟨288230376151711744, 0⟩, ⟨288230376151711, 1⟩, ⟨922695664147000069, 1800740004850003⟩, ⟨691268173122522317, 2403604070509768⟩, ⟨23058430092136939, 1⟩, ⟨576460752303423, 1⟩, ⟨384307168202282325, 1⟩, ⟨115292150460684697, 1⟩],
  #[⟨969749543262931155, 78000390521198⟩, ⟨1152921504606846976, 0⟩, ⟨0, 0⟩, ⟨576460752303423488, 0⟩, ⟨46116860184273879, 1⟩, ⟨288230376151711744, 0⟩, ⟨288230376151711, 1⟩, ⟨922695664147000069, 1800740004850003⟩, ⟨691268173122522317, 2403604070509768⟩, ⟨23058430092136939, 1⟩, ⟨576460752303423, 1⟩, ⟨384307168202282325, 1⟩, ⟨115292150460684697, 1⟩],
  #[⟨969749543262931155, 78000390521198⟩, ⟨1152921504606846976, 0⟩, ⟨0, 0⟩, ⟨576460752303423488, 0⟩, ⟨46116860184273879, 1⟩, ⟨288230376151711744, 0⟩, ⟨288230376151711, 1⟩, ⟨919087114012512536, 1807810129637532⟩, ⟨696058838319563355, 2387061126531272⟩, ⟨23058430092136939, 1⟩, ⟨576460752303423, 1⟩, ⟨384307168202282325, 1⟩, ⟨115292150460684697, 1⟩],
  #[⟨969749543262931155, 78000390521198⟩, ⟨1152921504606846976, 0⟩, ⟨0, 0⟩, ⟨576460752303423488, 0⟩, ⟨46116860184273879, 1⟩, ⟨288230376151711744, 0⟩, ⟨288230376151711, 1⟩, ⟨922695664147000069, 1800740004850003⟩, ⟨691268173122522317, 2403604070509768⟩, ⟨23058430092136939, 1⟩, ⟨576460752303423, 1⟩, ⟨384307168202282325, 1⟩, ⟨115292150460684697, 1⟩],
  #[⟨969749543262931155, 78000390521198⟩, ⟨1152921504606846976, 0⟩, ⟨0, 0⟩, ⟨576460752303423488, 0⟩, ⟨46116860184273879, 1⟩, ⟨288230376151711744, 0⟩, ⟨288230376151711, 1⟩, ⟨922695664147000069, 1800740004850003⟩, ⟨691268173122522317, 2403604070509768⟩, ⟨23058430092136939, 1⟩, ⟨576460752303423, 1⟩, ⟨384307168202282325, 1⟩, ⟨115292150460684697, 1⟩],
  #[⟨969749543262931155, 78000390521198⟩, ⟨1152921504606846976, 0⟩, ⟨0, 0⟩, ⟨576460752303423488, 0⟩, ⟨46116860184273879, 1⟩, ⟨288230376151711744, 0⟩, ⟨288230376151711, 1⟩, ⟨919087114012512536, 1807810129637532⟩, ⟨696058838319563355, 2387061126531272⟩, ⟨23058430092136939, 1⟩, ⟨576460752303423, 1⟩, ⟨384307168202282325, 1⟩, ⟨115292150460684697, 1⟩],
  #[⟨969749543262931155, 78000390521198⟩, ⟨1152921504606846976, 0⟩, ⟨0, 0⟩, ⟨576460752303423488, 0⟩, ⟨46116860184273879, 1⟩, ⟨288230376151711744, 0⟩, ⟨288230376151711, 1⟩, ⟨922695664147000069, 1800740004850003⟩, ⟨691268173122522317, 2403604070509768⟩, ⟨23058430092136939, 1⟩, ⟨576460752303423, 1⟩, ⟨384307168202282325, 1⟩, ⟨115292150460684697, 1⟩],
  #[⟨969749543262931155, 78000390521198⟩, ⟨1152921504606846976, 0⟩, ⟨0, 0⟩, ⟨576460752303423488, 0⟩, ⟨46116860184273879, 1⟩, ⟨288230376151711744, 0⟩, ⟨288230376151711, 1⟩, ⟨922695664147000069, 1800740004850003⟩, ⟨691268173122522317, 2403604070509768⟩, ⟨23058430092136939, 1⟩, ⟨576460752303423, 1⟩, ⟨384307168202282325, 1⟩, ⟨115292150460684697, 1⟩]
]

def inputs (k : Fin 42) : ℕ → RE :=
  makeInputs (intervalRead 60 xBoxes k.val) (intervalRead 60 yBoxes k.val)

def witnesses (k : Fin 42) : ℕ → RE :=
  intervalRead 60 ((allWitnesses[k.val]?).getD #[])

end Erdos513.Certificates.Spectral

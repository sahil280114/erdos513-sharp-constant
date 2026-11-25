import Erdos513.Certificates.IntervalAnnotatedDAG

/-! Section 4 angular-sign certificate. These proposed integer enclosures and
graph equations are checked by Lean's kernel; the generator is untrusted.
Original formulas: Howe--Huffman--Kohlmeyer--Kruer, Hexagon2611.00583v1. -/

set_option maxRecDepth 300000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Erdos513.Certificates.ThetaAngular
open Erdos513.Certificates.IntervalKernel


def graphTable : Annotated.Table (Option Instr) :=
  (.branch 297
    (.branch 148
      (.branch 74
        (.branch 37
          (.branch 18
            (.branch 9
              (.branch 4
                (.branch 2
                  (.branch 1
                    (.leaf ((some (.input 0))))
                    (.leaf ((some (.input 1)))))
                  (.branch 1
                    (.leaf ((some (.input 2))))
                    (.leaf ((some (.integer 1))))))
                (.branch 2
                  (.branch 1
                    (.leaf ((some (.integer 0))))
                    (.leaf ((some (.pow 1 2)))))
                  (.branch 1
                    (.leaf ((some (.neg 3))))
                    (.branch 1
                      (.leaf ((some (.add 5 6))))
                      (.leaf ((some (.add 5 3))))))))
              (.branch 4
                (.branch 2
                  (.branch 1
                    (.leaf ((some (.inv 8 0))))
                    (.leaf ((some (.mul 7 9)))))
                  (.branch 1
                    (.leaf ((some (.integer 2))))
                    (.leaf ((some (.mul 1 11))))))
                (.branch 2
                  (.branch 1
                    (.leaf ((some (.mul 12 9))))
                    (.leaf ((some (.mul 10 0)))))
                  (.branch 1
                    (.leaf ((some (.mul 13 4))))
                    (.branch 1
                      (.leaf ((some (.neg 15))))
                      (.leaf ((some (.add 14 16)))))))))
            (.branch 9
              (.branch 4
                (.branch 2
                  (.branch 1
                    (.leaf ((some (.mul 10 4))))
                    (.leaf ((some (.mul 13 0)))))
                  (.branch 1
                    (.leaf ((some (.add 18 19))))
                    (.leaf ((some (.mul 3 17))))))
                (.branch 2
                  (.branch 1
                    (.leaf ((some (.mul 4 20))))
                    (.leaf ((some (.neg 22)))))
                  (.branch 1
                    (.leaf ((some (.add 21 23))))
                    (.branch 1
                      (.leaf ((some (.mul 3 20))))
                      (.leaf ((some (.mul 4 17))))))))
              (.branch 5
                (.branch 2
                  (.branch 1
                    (.leaf ((some (.add 25 26))))
                    (.leaf ((some (.mul 24 17)))))
                  (.branch 1
                    (.leaf ((some (.mul 27 20))))
                    (.branch 1
                      (.leaf ((some (.neg 29))))
                      (.leaf ((some (.add 28 30)))))))
                (.branch 2
                  (.branch 1
                    (.leaf ((some (.mul 24 20))))
                    (.leaf ((some (.mul 27 17)))))
                  (.branch 1
                    (.leaf ((some (.add 32 33))))
                    (.branch 1
                      (.leaf ((some (.mul 31 17))))
                      (.leaf ((some (.mul 34 20))))))))))
          (.branch 18
            (.branch 9
              (.branch 4
                (.branch 2
                  (.branch 1
                    (.leaf ((some (.neg 36))))
                    (.leaf ((some (.add 35 37)))))
                  (.branch 1
                    (.leaf ((some (.mul 31 20))))
                    (.leaf ((some (.mul 34 17))))))
                (.branch 2
                  (.branch 1
                    (.leaf ((some (.add 39 40))))
                    (.leaf ((some (.mul 38 17)))))
                  (.branch 1
                    (.leaf ((some (.mul 41 20))))
                    (.branch 1
                      (.leaf ((some (.neg 43))))
                      (.leaf ((some (.add 42 44))))))))
              (.branch 4
                (.branch 2
                  (.branch 1
                    (.leaf ((some (.mul 38 20))))
                    (.leaf ((some (.mul 41 17)))))
                  (.branch 1
                    (.leaf ((some (.add 46 47))))
                    (.leaf ((some (.mul 45 17))))))
                (.branch 2
                  (.branch 1
                    (.leaf ((some (.mul 48 20))))
                    (.leaf ((some (.neg 50)))))
                  (.branch 1
                    (.leaf ((some (.add 49 51))))
                    (.branch 1
                      (.leaf ((some (.mul 45 20))))
                      (.leaf ((some (.mul 48 17)))))))))
            (.branch 9
              (.branch 4
                (.branch 2
                  (.branch 1
                    (.leaf ((some (.add 53 54))))
                    (.leaf ((some (.mul 52 17)))))
                  (.branch 1
                    (.leaf ((some (.mul 55 20))))
                    (.leaf ((some (.neg 57))))))
                (.branch 2
                  (.branch 1
                    (.leaf ((some (.add 56 58))))
                    (.leaf ((some (.mul 52 20)))))
                  (.branch 1
                    (.leaf ((some (.mul 55 17))))
                    (.branch 1
                      (.leaf ((some (.add 60 61))))
                      (.leaf ((some (.mul 59 17))))))))
              (.branch 5
                (.branch 2
                  (.branch 1
                    (.leaf ((some (.mul 62 20))))
                    (.leaf ((some (.neg 64)))))
                  (.branch 1
                    (.leaf ((some (.add 63 65))))
                    (.branch 1
                      (.leaf ((some (.mul 59 20))))
                      (.leaf ((some (.mul 62 17)))))))
                (.branch 2
                  (.branch 1
                    (.leaf ((some (.add 67 68))))
                    (.leaf ((some (.mul 66 17)))))
                  (.branch 1
                    (.leaf ((some (.mul 69 20))))
                    (.branch 1
                      (.leaf ((some (.neg 71))))
                      (.leaf ((some (.add 70 72)))))))))))
        (.branch 37
          (.branch 18
            (.branch 9
              (.branch 4
                (.branch 2
                  (.branch 1
                    (.leaf ((some (.mul 66 20))))
                    (.leaf ((some (.mul 69 17)))))
                  (.branch 1
                    (.leaf ((some (.add 74 75))))
                    (.leaf ((some (.mul 73 17))))))
                (.branch 2
                  (.branch 1
                    (.leaf ((some (.mul 76 20))))
                    (.leaf ((some (.neg 78)))))
                  (.branch 1
                    (.leaf ((some (.add 77 79))))
                    (.branch 1
                      (.leaf ((some (.mul 73 20))))
                      (.leaf ((some (.mul 76 17))))))))
              (.branch 4
                (.branch 2
                  (.branch 1
                    (.leaf ((some (.add 81 82))))
                    (.leaf ((some (.mul 80 17)))))
                  (.branch 1
                    (.leaf ((some (.mul 83 20))))
                    (.leaf ((some (.neg 85))))))
                (.branch 2
                  (.branch 1
                    (.leaf ((some (.add 84 86))))
                    (.leaf ((some (.mul 80 20)))))
                  (.branch 1
                    (.leaf ((some (.mul 83 17))))
                    (.branch 1
                      (.leaf ((some (.add 88 89))))
                      (.leaf ((some (.mul 87 17)))))))))
            (.branch 9
              (.branch 4
                (.branch 2
                  (.branch 1
                    (.leaf ((some (.mul 90 20))))
                    (.leaf ((some (.neg 92)))))
                  (.branch 1
                    (.leaf ((some (.add 91 93))))
                    (.leaf ((some (.mul 87 20))))))
                (.branch 2
                  (.branch 1
                    (.leaf ((some (.mul 90 17))))
                    (.leaf ((some (.add 95 96)))))
                  (.branch 1
                    (.leaf ((some (.mul 94 17))))
                    (.branch 1
                      (.leaf ((some (.mul 97 20))))
                      (.leaf ((some (.neg 99))))))))
              (.branch 5
                (.branch 2
                  (.branch 1
                    (.leaf ((some (.add 98 100))))
                    (.leaf ((some (.mul 94 20)))))
                  (.branch 1
                    (.leaf ((some (.mul 97 17))))
                    (.branch 1
                      (.leaf ((some (.add 102 103))))
                      (.leaf ((some (.mul 101 17)))))))
                (.branch 2
                  (.branch 1
                    (.leaf ((some (.mul 104 20))))
                    (.leaf ((some (.neg 106)))))
                  (.branch 1
                    (.leaf ((some (.add 105 107))))
                    (.branch 1
                      (.leaf ((some (.mul 101 20))))
                      (.leaf ((some (.mul 104 17))))))))))
          (.branch 18
            (.branch 9
              (.branch 4
                (.branch 2
                  (.branch 1
                    (.leaf ((some (.add 109 110))))
                    (.leaf ((some (.mul 108 17)))))
                  (.branch 1
                    (.leaf ((some (.mul 111 20))))
                    (.leaf ((some (.neg 113))))))
                (.branch 2
                  (.branch 1
                    (.leaf ((some (.add 112 114))))
                    (.leaf ((some (.mul 108 20)))))
                  (.branch 1
                    (.leaf ((some (.mul 111 17))))
                    (.branch 1
                      (.leaf ((some (.add 116 117))))
                      (.leaf ((some (.mul 115 17))))))))
              (.branch 4
                (.branch 2
                  (.branch 1
                    (.leaf ((some (.mul 118 20))))
                    (.leaf ((some (.neg 120)))))
                  (.branch 1
                    (.leaf ((some (.add 119 121))))
                    (.leaf ((some (.mul 115 20))))))
                (.branch 2
                  (.branch 1
                    (.leaf ((some (.mul 118 17))))
                    (.leaf ((some (.add 123 124)))))
                  (.branch 1
                    (.leaf ((some (.mul 122 17))))
                    (.branch 1
                      (.leaf ((some (.mul 125 20))))
                      (.leaf ((some (.neg 127)))))))))
            (.branch 9
              (.branch 4
                (.branch 2
                  (.branch 1
                    (.leaf ((some (.add 126 128))))
                    (.leaf ((some (.mul 122 20)))))
                  (.branch 1
                    (.leaf ((some (.mul 125 17))))
                    (.leaf ((some (.add 130 131))))))
                (.branch 2
                  (.branch 1
                    (.leaf ((some (.mul 129 17))))
                    (.leaf ((some (.mul 132 20)))))
                  (.branch 1
                    (.leaf ((some (.neg 134))))
                    (.branch 1
                      (.leaf ((some (.add 133 135))))
                      (.leaf ((some (.mul 129 20))))))))
              (.branch 5
                (.branch 2
                  (.branch 1
                    (.leaf ((some (.mul 132 17))))
                    (.leaf ((some (.add 137 138)))))
                  (.branch 1
                    (.leaf ((some (.mul 136 17))))
                    (.branch 1
                      (.leaf ((some (.mul 139 20))))
                      (.leaf ((some (.neg 141)))))))
                (.branch 2
                  (.branch 1
                    (.leaf ((some (.add 140 142))))
                    (.leaf ((some (.mul 136 20)))))
                  (.branch 1
                    (.leaf ((some (.mul 139 17))))
                    (.branch 1
                      (.leaf ((some (.add 144 145))))
                      (.leaf ((some (.mul 143 17))))))))))))
      (.branch 74
        (.branch 37
          (.branch 18
            (.branch 9
              (.branch 4
                (.branch 2
                  (.branch 1
                    (.leaf ((some (.mul 146 20))))
                    (.leaf ((some (.neg 148)))))
                  (.branch 1
                    (.leaf ((some (.add 147 149))))
                    (.leaf ((some (.mul 143 20))))))
                (.branch 2
                  (.branch 1
                    (.leaf ((some (.mul 146 17))))
                    (.leaf ((some (.add 151 152)))))
                  (.branch 1
                    (.leaf ((some (.mul 150 17))))
                    (.branch 1
                      (.leaf ((some (.mul 153 20))))
                      (.leaf ((some (.neg 155))))))))
              (.branch 4
                (.branch 2
                  (.branch 1
                    (.leaf ((some (.add 154 156))))
                    (.leaf ((some (.mul 150 20)))))
                  (.branch 1
                    (.leaf ((some (.mul 153 17))))
                    (.leaf ((some (.add 158 159))))))
                (.branch 2
                  (.branch 1
                    (.leaf ((some (.mul 157 17))))
                    (.leaf ((some (.mul 160 20)))))
                  (.branch 1
                    (.leaf ((some (.neg 162))))
                    (.branch 1
                      (.leaf ((some (.add 161 163))))
                      (.leaf ((some (.mul 157 20)))))))))
            (.branch 9
              (.branch 4
                (.branch 2
                  (.branch 1
                    (.leaf ((some (.mul 160 17))))
                    (.leaf ((some (.add 165 166)))))
                  (.branch 1
                    (.leaf ((some (.mul 164 17))))
                    (.leaf ((some (.mul 167 20))))))
                (.branch 2
                  (.branch 1
                    (.leaf ((some (.neg 169))))
                    (.leaf ((some (.add 168 170)))))
                  (.branch 1
                    (.leaf ((some (.mul 164 20))))
                    (.branch 1
                      (.leaf ((some (.mul 167 17))))
                      (.leaf ((some (.add 172 173))))))))
              (.branch 5
                (.branch 2
                  (.branch 1
                    (.leaf ((some (.mul 171 17))))
                    (.leaf ((some (.mul 174 20)))))
                  (.branch 1
                    (.leaf ((some (.neg 176))))
                    (.branch 1
                      (.leaf ((some (.add 175 177))))
                      (.leaf ((some (.mul 171 20)))))))
                (.branch 2
                  (.branch 1
                    (.leaf ((some (.mul 174 17))))
                    (.leaf ((some (.add 179 180)))))
                  (.branch 1
                    (.leaf ((some (.mul 178 17))))
                    (.branch 1
                      (.leaf ((some (.mul 181 20))))
                      (.leaf ((some (.neg 183))))))))))
          (.branch 18
            (.branch 9
              (.branch 4
                (.branch 2
                  (.branch 1
                    (.leaf ((some (.add 182 184))))
                    (.leaf ((some (.mul 178 20)))))
                  (.branch 1
                    (.leaf ((some (.mul 181 17))))
                    (.leaf ((some (.add 186 187))))))
                (.branch 2
                  (.branch 1
                    (.leaf ((some (.mul 185 17))))
                    (.leaf ((some (.mul 188 20)))))
                  (.branch 1
                    (.leaf ((some (.neg 190))))
                    (.branch 1
                      (.leaf ((some (.add 189 191))))
                      (.leaf ((some (.mul 185 20))))))))
              (.branch 4
                (.branch 2
                  (.branch 1
                    (.leaf ((some (.mul 188 17))))
                    (.leaf ((some (.add 193 194)))))
                  (.branch 1
                    (.leaf ((some (.mul 192 17))))
                    (.leaf ((some (.mul 195 20))))))
                (.branch 2
                  (.branch 1
                    (.leaf ((some (.neg 197))))
                    (.leaf ((some (.add 196 198)))))
                  (.branch 1
                    (.leaf ((some (.mul 192 20))))
                    (.branch 1
                      (.leaf ((some (.mul 195 17))))
                      (.leaf ((some (.add 200 201)))))))))
            (.branch 9
              (.branch 4
                (.branch 2
                  (.branch 1
                    (.leaf ((some (.mul 199 17))))
                    (.leaf ((some (.mul 202 20)))))
                  (.branch 1
                    (.leaf ((some (.neg 204))))
                    (.leaf ((some (.add 203 205))))))
                (.branch 2
                  (.branch 1
                    (.leaf ((some (.mul 199 20))))
                    (.leaf ((some (.mul 202 17)))))
                  (.branch 1
                    (.leaf ((some (.add 207 208))))
                    (.branch 1
                      (.leaf ((some (.mul 206 17))))
                      (.leaf ((some (.mul 209 20))))))))
              (.branch 5
                (.branch 2
                  (.branch 1
                    (.leaf ((some (.neg 211))))
                    (.leaf ((some (.add 210 212)))))
                  (.branch 1
                    (.leaf ((some (.mul 206 20))))
                    (.branch 1
                      (.leaf ((some (.mul 209 17))))
                      (.leaf ((some (.add 214 215)))))))
                (.branch 2
                  (.branch 1
                    (.leaf ((some (.mul 213 17))))
                    (.leaf ((some (.mul 216 20)))))
                  (.branch 1
                    (.leaf ((some (.neg 218))))
                    (.branch 1
                      (.leaf ((some (.add 217 219))))
                      (.leaf ((some (.mul 213 20)))))))))))
        (.branch 37
          (.branch 18
            (.branch 9
              (.branch 4
                (.branch 2
                  (.branch 1
                    (.leaf ((some (.mul 216 17))))
                    (.leaf ((some (.add 221 222)))))
                  (.branch 1
                    (.leaf ((some (.mul 220 17))))
                    (.leaf ((some (.mul 223 20))))))
                (.branch 2
                  (.branch 1
                    (.leaf ((some (.neg 225))))
                    (.leaf ((some (.add 224 226)))))
                  (.branch 1
                    (.leaf ((some (.mul 220 20))))
                    (.branch 1
                      (.leaf ((some (.mul 223 17))))
                      (.leaf ((some (.add 228 229))))))))
              (.branch 4
                (.branch 2
                  (.branch 1
                    (.leaf ((some (.mul 227 17))))
                    (.leaf ((some (.mul 230 20)))))
                  (.branch 1
                    (.leaf ((some (.neg 232))))
                    (.leaf ((some (.add 231 233))))))
                (.branch 2
                  (.branch 1
                    (.leaf ((some (.mul 227 20))))
                    (.leaf ((some (.mul 230 17)))))
                  (.branch 1
                    (.leaf ((some (.add 235 236))))
                    (.branch 1
                      (.leaf ((some (.mul 234 17))))
                      (.leaf ((some (.mul 237 20)))))))))
            (.branch 9
              (.branch 4
                (.branch 2
                  (.branch 1
                    (.leaf ((some (.neg 239))))
                    (.leaf ((some (.add 238 240)))))
                  (.branch 1
                    (.leaf ((some (.mul 234 20))))
                    (.leaf ((some (.mul 237 17))))))
                (.branch 2
                  (.branch 1
                    (.leaf ((some (.add 242 243))))
                    (.leaf ((some (.mul 241 17)))))
                  (.branch 1
                    (.leaf ((some (.mul 244 20))))
                    (.branch 1
                      (.leaf ((some (.neg 246))))
                      (.leaf ((some (.add 245 247))))))))
              (.branch 5
                (.branch 2
                  (.branch 1
                    (.leaf ((some (.mul 241 20))))
                    (.leaf ((some (.mul 244 17)))))
                  (.branch 1
                    (.leaf ((some (.add 249 250))))
                    (.branch 1
                      (.leaf ((some (.mul 248 17))))
                      (.leaf ((some (.mul 251 20)))))))
                (.branch 2
                  (.branch 1
                    (.leaf ((some (.neg 253))))
                    (.leaf ((some (.add 252 254)))))
                  (.branch 1
                    (.leaf ((some (.mul 248 20))))
                    (.branch 1
                      (.leaf ((some (.mul 251 17))))
                      (.leaf ((some (.add 256 257))))))))))
          (.branch 19
            (.branch 9
              (.branch 4
                (.branch 2
                  (.branch 1
                    (.leaf ((some (.mul 255 17))))
                    (.leaf ((some (.mul 258 20)))))
                  (.branch 1
                    (.leaf ((some (.neg 260))))
                    (.leaf ((some (.add 259 261))))))
                (.branch 2
                  (.branch 1
                    (.leaf ((some (.mul 255 20))))
                    (.leaf ((some (.mul 258 17)))))
                  (.branch 1
                    (.leaf ((some (.add 263 264))))
                    (.branch 1
                      (.leaf ((some (.mul 262 17))))
                      (.leaf ((some (.mul 265 20))))))))
              (.branch 5
                (.branch 2
                  (.branch 1
                    (.leaf ((some (.neg 267))))
                    (.leaf ((some (.add 266 268)))))
                  (.branch 1
                    (.leaf ((some (.mul 262 20))))
                    (.branch 1
                      (.leaf ((some (.mul 265 17))))
                      (.leaf ((some (.add 270 271)))))))
                (.branch 2
                  (.branch 1
                    (.leaf ((some (.integer 4))))
                    (.leaf ((some (.mul 2 273)))))
                  (.branch 1
                    (.leaf ((some (.integer 3))))
                    (.branch 1
                      (.leaf ((some (.neg 275))))
                      (.leaf ((some (.add 274 276)))))))))
            (.branch 9
              (.branch 4
                (.branch 2
                  (.branch 1
                    (.leaf ((some (.neg 11))))
                    (.leaf ((some (.add 274 278)))))
                  (.branch 1
                    (.leaf ((some (.mul 279 277))))
                    (.leaf ((some (.add 280 6))))))
                (.branch 2
                  (.branch 1
                    (.leaf ((some (.mul 277 273))))
                    (.leaf ((some (.mul 279 273)))))
                  (.branch 1
                    (.leaf ((some (.add 282 283))))
                    (.branch 1
                      (.leaf ((some (.neg 4))))
                      (.leaf ((some (.add 284 285))))))))
              (.branch 5
                (.branch 2
                  (.branch 1
                    (.leaf ((some (.integer 8))))
                    (.leaf ((some (.mul 273 287)))))
                  (.branch 1
                    (.leaf ((some (.mul 279 4))))
                    (.branch 1
                      (.leaf ((some (.add 288 289))))
                      (.leaf ((some (.add 290 285)))))))
                (.branch 2
                  (.branch 1
                    (.leaf ((some (.mul 279 281))))
                    (.leaf ((some (.neg 277)))))
                  (.branch 1
                    (.leaf ((some (.add 292 293))))
                    (.branch 1
                      (.leaf ((some (.mul 281 273))))
                      (.leaf ((some (.mul 279 286)))))))))))))
    (.branch 149
      (.branch 74
        (.branch 37
          (.branch 18
            (.branch 9
              (.branch 4
                (.branch 2
                  (.branch 1
                    (.leaf ((some (.add 295 296))))
                    (.leaf ((some (.neg 273)))))
                  (.branch 1
                    (.leaf ((some (.add 297 298))))
                    (.leaf ((some (.mul 286 287))))))
                (.branch 2
                  (.branch 1
                    (.leaf ((some (.mul 279 291))))
                    (.leaf ((some (.add 300 301)))))
                  (.branch 1
                    (.leaf ((some (.add 302 285))))
                    (.branch 1
                      (.leaf ((some (.mul 279 294))))
                      (.leaf ((some (.neg 281))))))))
              (.branch 4
                (.branch 2
                  (.branch 1
                    (.leaf ((some (.add 304 305))))
                    (.leaf ((some (.mul 294 273)))))
                  (.branch 1
                    (.leaf ((some (.mul 279 299))))
                    (.leaf ((some (.add 307 308))))))
                (.branch 2
                  (.branch 1
                    (.leaf ((some (.neg 286))))
                    (.leaf ((some (.add 309 310)))))
                  (.branch 1
                    (.leaf ((some (.mul 299 287))))
                    (.branch 1
                      (.leaf ((some (.mul 279 303))))
                      (.leaf ((some (.add 312 313)))))))))
            (.branch 9
              (.branch 4
                (.branch 2
                  (.branch 1
                    (.leaf ((some (.neg 291))))
                    (.leaf ((some (.add 314 315)))))
                  (.branch 1
                    (.leaf ((some (.mul 279 306))))
                    (.leaf ((some (.neg 294))))))
                (.branch 2
                  (.branch 1
                    (.leaf ((some (.add 317 318))))
                    (.leaf ((some (.mul 306 273)))))
                  (.branch 1
                    (.leaf ((some (.mul 279 311))))
                    (.branch 1
                      (.leaf ((some (.add 320 321))))
                      (.leaf ((some (.neg 299))))))))
              (.branch 5
                (.branch 2
                  (.branch 1
                    (.leaf ((some (.add 322 323))))
                    (.leaf ((some (.mul 311 287)))))
                  (.branch 1
                    (.leaf ((some (.mul 279 316))))
                    (.branch 1
                      (.leaf ((some (.add 325 326))))
                      (.leaf ((some (.neg 303)))))))
                (.branch 2
                  (.branch 1
                    (.leaf ((some (.add 327 328))))
                    (.leaf ((some (.mul 279 319)))))
                  (.branch 1
                    (.leaf ((some (.neg 306))))
                    (.branch 1
                      (.leaf ((some (.add 330 331))))
                      (.leaf ((some (.mul 319 273))))))))))
          (.branch 18
            (.branch 9
              (.branch 4
                (.branch 2
                  (.branch 1
                    (.leaf ((some (.mul 279 324))))
                    (.leaf ((some (.add 333 334)))))
                  (.branch 1
                    (.leaf ((some (.neg 311))))
                    (.leaf ((some (.add 335 336))))))
                (.branch 2
                  (.branch 1
                    (.leaf ((some (.mul 324 287))))
                    (.leaf ((some (.mul 279 329)))))
                  (.branch 1
                    (.leaf ((some (.add 338 339))))
                    (.branch 1
                      (.leaf ((some (.neg 316))))
                      (.leaf ((some (.add 340 341))))))))
              (.branch 4
                (.branch 2
                  (.branch 1
                    (.leaf ((some (.mul 279 332))))
                    (.leaf ((some (.neg 319)))))
                  (.branch 1
                    (.leaf ((some (.add 343 344))))
                    (.leaf ((some (.mul 332 273))))))
                (.branch 2
                  (.branch 1
                    (.leaf ((some (.mul 279 337))))
                    (.leaf ((some (.add 346 347)))))
                  (.branch 1
                    (.leaf ((some (.neg 324))))
                    (.branch 1
                      (.leaf ((some (.add 348 349))))
                      (.leaf ((some (.mul 337 287)))))))))
            (.branch 9
              (.branch 4
                (.branch 2
                  (.branch 1
                    (.leaf ((some (.mul 279 342))))
                    (.leaf ((some (.add 351 352)))))
                  (.branch 1
                    (.leaf ((some (.neg 329))))
                    (.leaf ((some (.add 353 354))))))
                (.branch 2
                  (.branch 1
                    (.leaf ((some (.mul 279 345))))
                    (.leaf ((some (.neg 332)))))
                  (.branch 1
                    (.leaf ((some (.add 356 357))))
                    (.branch 1
                      (.leaf ((some (.mul 345 273))))
                      (.leaf ((some (.mul 279 350))))))))
              (.branch 5
                (.branch 2
                  (.branch 1
                    (.leaf ((some (.add 359 360))))
                    (.leaf ((some (.neg 337)))))
                  (.branch 1
                    (.leaf ((some (.add 361 362))))
                    (.branch 1
                      (.leaf ((some (.mul 350 287))))
                      (.leaf ((some (.mul 279 355)))))))
                (.branch 2
                  (.branch 1
                    (.leaf ((some (.add 364 365))))
                    (.leaf ((some (.neg 342)))))
                  (.branch 1
                    (.leaf ((some (.add 366 367))))
                    (.branch 1
                      (.leaf ((some (.mul 3 3))))
                      (.leaf ((some (.mul 4 4)))))))))))
        (.branch 37
          (.branch 18
            (.branch 9
              (.branch 4
                (.branch 2
                  (.branch 1
                    (.leaf ((some (.neg 370))))
                    (.leaf ((some (.add 369 371)))))
                  (.branch 1
                    (.leaf ((some (.mul 3 4))))
                    (.leaf ((some (.mul 4 3))))))
                (.branch 2
                  (.branch 1
                    (.leaf ((some (.add 373 374))))
                    (.leaf ((some (.add 4 372)))))
                  (.branch 1
                    (.leaf ((some (.add 4 375))))
                    (.branch 1
                      (.leaf ((some (.mul 24 277))))
                      (.leaf ((some (.mul 27 4))))))))
              (.branch 4
                (.branch 2
                  (.branch 1
                    (.leaf ((some (.neg 379))))
                    (.leaf ((some (.add 378 380)))))
                  (.branch 1
                    (.leaf ((some (.mul 24 4))))
                    (.leaf ((some (.mul 27 277))))))
                (.branch 2
                  (.branch 1
                    (.leaf ((some (.add 382 383))))
                    (.leaf ((some (.add 376 381)))))
                  (.branch 1
                    (.leaf ((some (.add 377 384))))
                    (.branch 1
                      (.leaf ((some (.mul 38 281))))
                      (.leaf ((some (.mul 41 4)))))))))
            (.branch 9
              (.branch 4
                (.branch 2
                  (.branch 1
                    (.leaf ((some (.neg 388))))
                    (.leaf ((some (.add 387 389)))))
                  (.branch 1
                    (.leaf ((some (.mul 38 4))))
                    (.leaf ((some (.mul 41 281))))))
                (.branch 2
                  (.branch 1
                    (.leaf ((some (.add 391 392))))
                    (.leaf ((some (.add 385 390)))))
                  (.branch 1
                    (.leaf ((some (.add 386 393))))
                    (.branch 1
                      (.leaf ((some (.mul 59 294))))
                      (.leaf ((some (.mul 62 4))))))))
              (.branch 5
                (.branch 2
                  (.branch 1
                    (.leaf ((some (.neg 397))))
                    (.leaf ((some (.add 396 398)))))
                  (.branch 1
                    (.leaf ((some (.mul 59 4))))
                    (.branch 1
                      (.leaf ((some (.mul 62 294))))
                      (.leaf ((some (.add 400 401)))))))
                (.branch 2
                  (.branch 1
                    (.leaf ((some (.add 394 399))))
                    (.leaf ((some (.add 395 402)))))
                  (.branch 1
                    (.leaf ((some (.mul 87 306))))
                    (.branch 1
                      (.leaf ((some (.mul 90 4))))
                      (.leaf ((some (.neg 406))))))))))
          (.branch 19
            (.branch 9
              (.branch 4
                (.branch 2
                  (.branch 1
                    (.leaf ((some (.add 405 407))))
                    (.leaf ((some (.mul 87 4)))))
                  (.branch 1
                    (.leaf ((some (.mul 90 306))))
                    (.leaf ((some (.add 409 410))))))
                (.branch 2
                  (.branch 1
                    (.leaf ((some (.add 403 408))))
                    (.leaf ((some (.add 404 411)))))
                  (.branch 1
                    (.leaf ((some (.mul 122 319))))
                    (.branch 1
                      (.leaf ((some (.mul 125 4))))
                      (.leaf ((some (.neg 415))))))))
              (.branch 5
                (.branch 2
                  (.branch 1
                    (.leaf ((some (.add 414 416))))
                    (.leaf ((some (.mul 122 4)))))
                  (.branch 1
                    (.leaf ((some (.mul 125 319))))
                    (.branch 1
                      (.leaf ((some (.add 418 419))))
                      (.leaf ((some (.add 412 417)))))))
                (.branch 2
                  (.branch 1
                    (.leaf ((some (.add 413 420))))
                    (.leaf ((some (.mul 164 332)))))
                  (.branch 1
                    (.leaf ((some (.mul 167 4))))
                    (.branch 1
                      (.leaf ((some (.neg 424))))
                      (.leaf ((some (.add 423 425)))))))))
            (.branch 9
              (.branch 4
                (.branch 2
                  (.branch 1
                    (.leaf ((some (.mul 164 4))))
                    (.leaf ((some (.mul 167 332)))))
                  (.branch 1
                    (.leaf ((some (.add 427 428))))
                    (.leaf ((some (.add 421 426))))))
                (.branch 2
                  (.branch 1
                    (.leaf ((some (.add 422 429))))
                    (.leaf ((some (.mul 213 345)))))
                  (.branch 1
                    (.leaf ((some (.mul 216 4))))
                    (.branch 1
                      (.leaf ((some (.neg 433))))
                      (.leaf ((some (.add 432 434))))))))
              (.branch 5
                (.branch 2
                  (.branch 1
                    (.leaf ((some (.mul 213 4))))
                    (.leaf ((some (.mul 216 345)))))
                  (.branch 1
                    (.leaf ((some (.add 436 437))))
                    (.branch 1
                      (.leaf ((some (.add 430 435))))
                      (.leaf ((some (.add 431 438)))))))
                (.branch 2
                  (.branch 1
                    (.leaf ((some (.mul 269 358))))
                    (.leaf ((some (.mul 272 4)))))
                  (.branch 1
                    (.leaf ((some (.neg 442))))
                    (.branch 1
                      (.leaf ((some (.add 441 443))))
                      (.leaf ((some (.mul 269 4))))))))))))
      (.branch 74
        (.branch 37
          (.branch 18
            (.branch 9
              (.branch 4
                (.branch 2
                  (.branch 1
                    (.leaf ((some (.mul 272 358))))
                    (.leaf ((some (.add 445 446)))))
                  (.branch 1
                    (.leaf ((some (.add 439 444))))
                    (.leaf ((some (.add 440 447))))))
                (.branch 2
                  (.branch 1
                    (.leaf ((some (.input 3))))
                    (.leaf ((some (.add 448 450)))))
                  (.branch 1
                    (.leaf ((some (.input 4))))
                    (.branch 1
                      (.leaf ((some (.add 449 452))))
                      (.leaf ((some (.add 373 371))))))))
              (.branch 4
                (.branch 2
                  (.branch 1
                    (.leaf ((some (.add 373 370))))
                    (.leaf ((some (.add 4 454)))))
                  (.branch 1
                    (.leaf ((some (.add 4 455))))
                    (.leaf ((some (.mul 24 273))))))
                (.branch 2
                  (.branch 1
                    (.leaf ((some (.add 458 380))))
                    (.leaf ((some (.mul 27 273)))))
                  (.branch 1
                    (.leaf ((some (.add 382 460))))
                    (.branch 1
                      (.leaf ((some (.add 456 459))))
                      (.leaf ((some (.add 457 461)))))))))
            (.branch 9
              (.branch 4
                (.branch 2
                  (.branch 1
                    (.leaf ((some (.mul 38 286))))
                    (.leaf ((some (.add 464 389)))))
                  (.branch 1
                    (.leaf ((some (.mul 41 286))))
                    (.leaf ((some (.add 391 466))))))
                (.branch 2
                  (.branch 1
                    (.leaf ((some (.add 462 465))))
                    (.leaf ((some (.add 463 467)))))
                  (.branch 1
                    (.leaf ((some (.mul 59 299))))
                    (.branch 1
                      (.leaf ((some (.add 470 398))))
                      (.leaf ((some (.mul 62 299))))))))
              (.branch 5
                (.branch 2
                  (.branch 1
                    (.leaf ((some (.add 400 472))))
                    (.leaf ((some (.add 468 471)))))
                  (.branch 1
                    (.leaf ((some (.add 469 473))))
                    (.branch 1
                      (.leaf ((some (.mul 87 311))))
                      (.leaf ((some (.add 476 407)))))))
                (.branch 2
                  (.branch 1
                    (.leaf ((some (.mul 90 311))))
                    (.leaf ((some (.add 409 478)))))
                  (.branch 1
                    (.leaf ((some (.add 474 477))))
                    (.branch 1
                      (.leaf ((some (.add 475 479))))
                      (.leaf ((some (.mul 122 324))))))))))
          (.branch 18
            (.branch 9
              (.branch 4
                (.branch 2
                  (.branch 1
                    (.leaf ((some (.add 482 416))))
                    (.leaf ((some (.mul 125 324)))))
                  (.branch 1
                    (.leaf ((some (.add 418 484))))
                    (.leaf ((some (.add 480 483))))))
                (.branch 2
                  (.branch 1
                    (.leaf ((some (.add 481 485))))
                    (.leaf ((some (.mul 164 337)))))
                  (.branch 1
                    (.leaf ((some (.add 488 425))))
                    (.branch 1
                      (.leaf ((some (.mul 167 337))))
                      (.leaf ((some (.add 427 490))))))))
              (.branch 4
                (.branch 2
                  (.branch 1
                    (.leaf ((some (.add 486 489))))
                    (.leaf ((some (.add 487 491)))))
                  (.branch 1
                    (.leaf ((some (.mul 213 350))))
                    (.leaf ((some (.add 494 434))))))
                (.branch 2
                  (.branch 1
                    (.leaf ((some (.mul 216 350))))
                    (.leaf ((some (.add 436 496)))))
                  (.branch 1
                    (.leaf ((some (.add 492 495))))
                    (.branch 1
                      (.leaf ((some (.add 493 497))))
                      (.leaf ((some (.mul 269 363)))))))))
            (.branch 9
              (.branch 4
                (.branch 2
                  (.branch 1
                    (.leaf ((some (.add 500 443))))
                    (.leaf ((some (.mul 272 363)))))
                  (.branch 1
                    (.leaf ((some (.add 445 502))))
                    (.leaf ((some (.add 498 501))))))
                (.branch 2
                  (.branch 1
                    (.leaf ((some (.add 499 503))))
                    (.leaf ((some (.input 5)))))
                  (.branch 1
                    (.leaf ((some (.add 504 506))))
                    (.branch 1
                      (.leaf ((some (.input 6))))
                      (.leaf ((some (.add 505 508))))))))
              (.branch 5
                (.branch 2
                  (.branch 1
                    (.leaf ((some (.add 382 380))))
                    (.leaf ((some (.add 382 379)))))
                  (.branch 1
                    (.leaf ((some (.add 456 510))))
                    (.branch 1
                      (.leaf ((some (.add 457 511))))
                      (.leaf ((some (.mul 38 291)))))))
                (.branch 2
                  (.branch 1
                    (.leaf ((some (.add 514 389))))
                    (.leaf ((some (.mul 41 291)))))
                  (.branch 1
                    (.leaf ((some (.add 391 516))))
                    (.branch 1
                      (.leaf ((some (.add 512 515))))
                      (.leaf ((some (.add 513 517)))))))))))
        (.branch 37
          (.branch 18
            (.branch 9
              (.branch 4
                (.branch 2
                  (.branch 1
                    (.leaf ((some (.mul 59 303))))
                    (.leaf ((some (.add 520 398)))))
                  (.branch 1
                    (.leaf ((some (.mul 62 303))))
                    (.leaf ((some (.add 400 522))))))
                (.branch 2
                  (.branch 1
                    (.leaf ((some (.add 518 521))))
                    (.leaf ((some (.add 519 523)))))
                  (.branch 1
                    (.leaf ((some (.mul 87 316))))
                    (.branch 1
                      (.leaf ((some (.add 526 407))))
                      (.leaf ((some (.mul 90 316))))))))
              (.branch 4
                (.branch 2
                  (.branch 1
                    (.leaf ((some (.add 409 528))))
                    (.leaf ((some (.add 524 527)))))
                  (.branch 1
                    (.leaf ((some (.add 525 529))))
                    (.leaf ((some (.mul 122 329))))))
                (.branch 2
                  (.branch 1
                    (.leaf ((some (.add 532 416))))
                    (.leaf ((some (.mul 125 329)))))
                  (.branch 1
                    (.leaf ((some (.add 418 534))))
                    (.branch 1
                      (.leaf ((some (.add 530 533))))
                      (.leaf ((some (.add 531 535)))))))))
            (.branch 9
              (.branch 4
                (.branch 2
                  (.branch 1
                    (.leaf ((some (.mul 164 342))))
                    (.leaf ((some (.add 538 425)))))
                  (.branch 1
                    (.leaf ((some (.mul 167 342))))
                    (.leaf ((some (.add 427 540))))))
                (.branch 2
                  (.branch 1
                    (.leaf ((some (.add 536 539))))
                    (.leaf ((some (.add 537 541)))))
                  (.branch 1
                    (.leaf ((some (.mul 213 355))))
                    (.branch 1
                      (.leaf ((some (.add 544 434))))
                      (.leaf ((some (.mul 216 355))))))))
              (.branch 5
                (.branch 2
                  (.branch 1
                    (.leaf ((some (.add 436 546))))
                    (.leaf ((some (.add 542 545)))))
                  (.branch 1
                    (.leaf ((some (.add 543 547))))
                    (.branch 1
                      (.leaf ((some (.mul 269 368))))
                      (.leaf ((some (.add 550 443)))))))
                (.branch 2
                  (.branch 1
                    (.leaf ((some (.mul 272 368))))
                    (.leaf ((some (.add 445 552)))))
                  (.branch 1
                    (.leaf ((some (.add 548 551))))
                    (.branch 1
                      (.leaf ((some (.add 549 553))))
                      (.leaf ((some (.input 7))))))))))
          (.branch 19
            (.branch 9
              (.branch 4
                (.branch 2
                  (.branch 1
                    (.leaf ((some (.add 554 556))))
                    (.leaf ((some (.input 8)))))
                  (.branch 1
                    (.leaf ((some (.add 555 558))))
                    (.leaf ((some (.pow 451 2))))))
                (.branch 2
                  (.branch 1
                    (.leaf ((some (.pow 453 2))))
                    (.leaf ((some (.add 560 561)))))
                  (.branch 1
                    (.leaf ((some (.mul 562 273))))
                    (.branch 1
                      (.leaf ((some (.mul 2 287))))
                      (.leaf ((some (.neg 453))))))))
              (.branch 5
                (.branch 2
                  (.branch 1
                    (.leaf ((some (.mul 507 451))))
                    (.leaf ((some (.mul 509 565)))))
                  (.branch 1
                    (.leaf ((some (.neg 567))))
                    (.branch 1
                      (.leaf ((some (.add 566 568))))
                      (.leaf ((some (.mul 507 565)))))))
                (.branch 2
                  (.branch 1
                    (.leaf ((some (.mul 509 451))))
                    (.leaf ((some (.add 570 571)))))
                  (.branch 1
                    (.leaf ((some (.mul 564 569))))
                    (.branch 1
                      (.leaf ((some (.add 563 573))))
                      (.leaf ((some (.integer 16)))))))))
            (.branch 9
              (.branch 4
                (.branch 2
                  (.branch 1
                    (.leaf ((some (.mul 569 575))))
                    (.leaf ((some (.mul 557 451)))))
                  (.branch 1
                    (.leaf ((some (.mul 559 565))))
                    (.leaf ((some (.neg 578))))))
                (.branch 2
                  (.branch 1
                    (.leaf ((some (.add 577 579))))
                    (.leaf ((some (.mul 557 565)))))
                  (.branch 1
                    (.leaf ((some (.mul 559 451))))
                    (.branch 1
                      (.leaf ((some (.add 581 582))))
                      (.leaf ((some (.pow 507 2))))))))
              (.branch 5
                (.branch 2
                  (.branch 1
                    (.leaf ((some (.pow 509 2))))
                    (.leaf ((some (.add 584 585)))))
                  (.branch 1
                    (.leaf ((some (.add 580 586))))
                    (.branch 1
                      (.leaf ((some (.mul 564 587))))
                      (.leaf ((some (.add 576 588)))))))
                (.branch 2
                  (.branch 1
                    (.leaf ((some (.input 9))))
                    (.leaf ((some (.input 10)))))
                  (.branch 1
                    (.leaf ((some (.mul 590 574))))
                    (.branch 1
                      (.leaf ((some (.mul 591 589))))
                      (.leaf ((some (.add 592 593))))))))))))))

def graph : Annotated.Graph := ⟨595,graphTable.get none⟩

theorem graph_size : graph.size = 595 := by decide

def outputs : List ℕ := [594]

def regionRanges : Array (ℚ × ℚ) := #[
  (0, (31 / 50)),
  ((31 / 50), (33 / 50)),
  ((33 / 50), (43 / 50)),
  ((43 / 50), (9 / 10)),
  ((9 / 10), 1),
  ((633 / 1000), (633 / 1000)),
  ((643 / 1000), (643 / 1000))
]

def regionMultipliers : Array (ℚ × ℚ) := #[
  (1, 0),
  (0, -1),
  (-1, 0),
  (0, 1),
  (1, 0),
  (1, 0),
  (-1, 0)
]

def regionRange (kind : Fin 7) : ℚ × ℚ := (regionRanges[kind.val]?).getD (0,0)
def multipliers (kind : Fin 7) : ℚ × ℚ := (regionMultipliers[kind.val]?).getD (0,0)

def leafKinds : Array (Fin 7) := #[⟨0,by decide⟩, ⟨0,by decide⟩, ⟨0,by decide⟩, ⟨0,by decide⟩, ⟨0,by decide⟩, ⟨0,by decide⟩, ⟨0,by decide⟩, ⟨0,by decide⟩, ⟨0,by decide⟩, ⟨0,by decide⟩, ⟨1,by decide⟩, ⟨2,by decide⟩, ⟨2,by decide⟩, ⟨2,by decide⟩, ⟨2,by decide⟩, ⟨2,by decide⟩, ⟨2,by decide⟩, ⟨2,by decide⟩, ⟨2,by decide⟩, ⟨2,by decide⟩, ⟨2,by decide⟩, ⟨2,by decide⟩, ⟨2,by decide⟩, ⟨2,by decide⟩, ⟨2,by decide⟩, ⟨2,by decide⟩, ⟨2,by decide⟩, ⟨3,by decide⟩, ⟨4,by decide⟩, ⟨4,by decide⟩, ⟨4,by decide⟩, ⟨4,by decide⟩, ⟨4,by decide⟩, ⟨5,by decide⟩, ⟨6,by decide⟩]

def yRanges : Array (ℚ × ℚ) := #[
  (0, (31 / 100)),
  ((31 / 100), (93 / 200)),
  ((93 / 200), (403 / 800)),
  ((403 / 800), (217 / 400)),
  ((217 / 400), (899 / 1600)),
  ((899 / 1600), (93 / 160)),
  ((93 / 160), (961 / 1600)),
  ((961 / 1600), (1953 / 3200)),
  ((1953 / 3200), (3937 / 6400)),
  ((3937 / 6400), (31 / 50)),
  ((31 / 50), (33 / 50)),
  ((33 / 50), (533 / 800)),
  ((533 / 800), (269 / 400)),
  ((269 / 400), (137 / 200)),
  ((137 / 200), (279 / 400)),
  ((279 / 400), (71 / 100)),
  ((71 / 100), (289 / 400)),
  ((289 / 400), (147 / 200)),
  ((147 / 200), (19 / 25)),
  ((19 / 25), (157 / 200)),
  ((157 / 200), (319 / 400)),
  ((319 / 400), (81 / 100)),
  ((81 / 100), (329 / 400)),
  ((329 / 400), (167 / 200)),
  ((167 / 200), (339 / 400)),
  ((339 / 400), (683 / 800)),
  ((683 / 800), (43 / 50)),
  ((43 / 50), (9 / 10)),
  ((9 / 10), (29 / 32)),
  ((29 / 32), (73 / 80)),
  ((73 / 80), (37 / 40)),
  ((37 / 40), (19 / 20)),
  ((19 / 20), 1),
  ((633 / 1000), (633 / 1000)),
  ((643 / 1000), (643 / 1000))
]

def allInputs : Array (Array RE) := #[
  #[⟨323106251666068865, 172938225691028⟩, ⟨501071215117181764, 126821365506754⟩, ⟨178702833214061281, 178702833214061282⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨1152921504606846976, 0⟩, ⟨0, 0⟩],
  #[⟨323106251666068865, 172938225691028⟩, ⟨501071215117181764, 126821365506754⟩, ⟨446757083035153203, 89351416607030641⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨1152921504606846976, 0⟩, ⟨0, 0⟩],
  #[⟨323106251666068865, 172938225691028⟩, ⟨501071215117181764, 126821365506754⟩, ⟨558446353793941504, 22337854151757661⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨1152921504606846976, 0⟩, ⟨0, 0⟩],
  #[⟨323106251666068865, 172938225691028⟩, ⟨501071215117181764, 126821365506754⟩, ⟨603122062097456824, 22337854151757661⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨1152921504606846976, 0⟩, ⟨0, 0⟩],
  #[⟨323106251666068865, 172938225691028⟩, ⟨501071215117181764, 126821365506754⟩, ⟨636628843325093314, 11168927075878831⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨1152921504606846976, 0⟩, ⟨0, 0⟩],
  #[⟨323106251666068865, 172938225691028⟩, ⟨501071215117181764, 126821365506754⟩, ⟨658966697476850974, 11168927075878831⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨1152921504606846976, 0⟩, ⟨0, 0⟩],
  #[⟨323106251666068865, 172938225691028⟩, ⟨501071215117181764, 126821365506754⟩, ⟨681304551628608634, 11168927075878831⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨1152921504606846976, 0⟩, ⟨0, 0⟩],
  #[⟨323106251666068865, 172938225691028⟩, ⟨501071215117181764, 126821365506754⟩, ⟨698057942242426880, 5584463537939416⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨1152921504606846976, 0⟩, ⟨0, 0⟩],
  #[⟨323106251666068865, 172938225691028⟩, ⟨501071215117181764, 126821365506754⟩, ⟨706434637549336003, 2792231768969708⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨1152921504606846976, 0⟩, ⟨0, 0⟩],
  #[⟨323106251666068865, 172938225691028⟩, ⟨501071215117181764, 126821365506754⟩, ⟨712019101087275418, 2792231768969708⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨1152921504606846976, 0⟩, ⟨0, 0⟩],
  #[⟨323106251666068865, 172938225691028⟩, ⟨501071215117181764, 126821365506754⟩, ⟨737869762948382065, 23058430092136940⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨0, 0⟩, ⟨(-1152921504606846976), 0⟩],
  #[⟨323106251666068865, 172938225691028⟩, ⟨501071215117181764, 126821365506754⟩, ⟨764531072742415401, 3602879701896397⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨(-1152921504606846976), 0⟩, ⟨0, 0⟩],
  #[⟨323106251666068865, 172938225691028⟩, ⟨501071215117181764, 126821365506754⟩, ⟨771736832146208194, 3602879701896398⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨(-1152921504606846976), 0⟩, ⟨0, 0⟩],
  #[⟨323106251666068865, 172938225691028⟩, ⟨501071215117181764, 126821365506754⟩, ⟨782545471251897385, 7205759403792794⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨(-1152921504606846976), 0⟩, ⟨0, 0⟩],
  #[⟨323106251666068865, 172938225691028⟩, ⟨501071215117181764, 126821365506754⟩, ⟨796956990059482972, 7205759403792794⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨(-1152921504606846976), 0⟩, ⟨0, 0⟩],
  #[⟨323106251666068865, 172938225691028⟩, ⟨501071215117181764, 126821365506754⟩, ⟨811368508867068559, 7205759403792794⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨(-1152921504606846976), 0⟩, ⟨0, 0⟩],
  #[⟨323106251666068865, 172938225691028⟩, ⟨501071215117181764, 126821365506754⟩, ⟨825780027674654146, 7205759403792795⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨(-1152921504606846976), 0⟩, ⟨0, 0⟩],
  #[⟨323106251666068865, 172938225691028⟩, ⟨501071215117181764, 126821365506754⟩, ⟨840191546482239734, 7205759403792794⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨(-1152921504606846976), 0⟩, ⟨0, 0⟩],
  #[⟨323106251666068865, 172938225691028⟩, ⟨501071215117181764, 126821365506754⟩, ⟨861808824693618114, 14411518807585588⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨(-1152921504606846976), 0⟩, ⟨0, 0⟩],
  #[⟨323106251666068865, 172938225691028⟩, ⟨501071215117181764, 126821365506754⟩, ⟨890631862308789289, 14411518807585588⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨(-1152921504606846976), 0⟩, ⟨0, 0⟩],
  #[⟨323106251666068865, 172938225691028⟩, ⟨501071215117181764, 126821365506754⟩, ⟨912249140520167670, 7205759403792794⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨(-1152921504606846976), 0⟩, ⟨0, 0⟩],
  #[⟨323106251666068865, 172938225691028⟩, ⟨501071215117181764, 126821365506754⟩, ⟨926660659327753257, 7205759403792794⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨(-1152921504606846976), 0⟩, ⟨0, 0⟩],
  #[⟨323106251666068865, 172938225691028⟩, ⟨501071215117181764, 126821365506754⟩, ⟨941072178135338844, 7205759403792794⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨(-1152921504606846976), 0⟩, ⟨0, 0⟩],
  #[⟨323106251666068865, 172938225691028⟩, ⟨501071215117181764, 126821365506754⟩, ⟨955483696942924431, 7205759403792794⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨(-1152921504606846976), 0⟩, ⟨0, 0⟩],
  #[⟨323106251666068865, 172938225691028⟩, ⟨501071215117181764, 126821365506754⟩, ⟨969895215750510018, 7205759403792795⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨(-1152921504606846976), 0⟩, ⟨0, 0⟩],
  #[⟨323106251666068865, 172938225691028⟩, ⟨501071215117181764, 126821365506754⟩, ⟨980703854856199209, 3602879701896397⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨(-1152921504606846976), 0⟩, ⟨0, 0⟩],
  #[⟨323106251666068865, 172938225691028⟩, ⟨501071215117181764, 126821365506754⟩, ⟨987909614259992002, 3602879701896398⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨(-1152921504606846976), 0⟩, ⟨0, 0⟩],
  #[⟨323106251666068865, 172938225691028⟩, ⟨501071215117181764, 126821365506754⟩, ⟨1014570924054025339, 23058430092136940⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨0, 0⟩, ⟨1152921504606846976, 0⟩],
  #[⟨323106251666068865, 172938225691028⟩, ⟨501071215117181764, 126821365506754⟩, ⟨1041232233848058675, 3602879701896397⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨1152921504606846976, 0⟩, ⟨0, 0⟩],
  #[⟨323106251666068865, 172938225691028⟩, ⟨501071215117181764, 126821365506754⟩, ⟨1048437993251851469, 3602879701896397⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨1152921504606846976, 0⟩, ⟨0, 0⟩],
  #[⟨323106251666068865, 172938225691028⟩, ⟨501071215117181764, 126821365506754⟩, ⟨1059246632357540659, 7205759403792794⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨1152921504606846976, 0⟩, ⟨0, 0⟩],
  #[⟨323106251666068865, 172938225691028⟩, ⟨501071215117181764, 126821365506754⟩, ⟨1080863910568919040, 14411518807585588⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨1152921504606846976, 0⟩, ⟨0, 0⟩],
  #[⟨323106251666068865, 172938225691028⟩, ⟨501071215117181764, 126821365506754⟩, ⟨1124098466991675801, 28823037615171175⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨1152921504606846976, 0⟩, ⟨0, 0⟩],
  #[⟨323106251666068865, 172938225691028⟩, ⟨501071215117181764, 126821365506754⟩, ⟨729799312416134135, 1⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨1152921504606846976, 0⟩, ⟨0, 0⟩],
  #[⟨323106251666068865, 172938225691028⟩, ⟨501071215117181764, 126821365506754⟩, ⟨741328527462202605, 1⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨0, 11529215047⟩, ⟨(-1152921504606846976), 0⟩, ⟨0, 0⟩]
]

def allWitnesses : Array (Array RE) := #[
  #[⟨969749543262931155, 78000390521198⟩],
  #[⟨969749543262931155, 78000390521198⟩],
  #[⟨969749543262931155, 78000390521198⟩],
  #[⟨969749543262931155, 78000390521198⟩],
  #[⟨969749543262931155, 78000390521198⟩],
  #[⟨969749543262931155, 78000390521198⟩],
  #[⟨969749543262931155, 78000390521198⟩],
  #[⟨969749543262931155, 78000390521198⟩],
  #[⟨969749543262931155, 78000390521198⟩],
  #[⟨969749543262931155, 78000390521198⟩],
  #[⟨969749543262931155, 78000390521198⟩],
  #[⟨969749543262931155, 78000390521198⟩],
  #[⟨969749543262931155, 78000390521198⟩],
  #[⟨969749543262931155, 78000390521198⟩],
  #[⟨969749543262931155, 78000390521198⟩],
  #[⟨969749543262931155, 78000390521198⟩],
  #[⟨969749543262931155, 78000390521198⟩],
  #[⟨969749543262931155, 78000390521198⟩],
  #[⟨969749543262931155, 78000390521198⟩],
  #[⟨969749543262931155, 78000390521198⟩],
  #[⟨969749543262931155, 78000390521198⟩],
  #[⟨969749543262931155, 78000390521198⟩],
  #[⟨969749543262931155, 78000390521198⟩],
  #[⟨969749543262931155, 78000390521198⟩],
  #[⟨969749543262931155, 78000390521198⟩],
  #[⟨969749543262931155, 78000390521198⟩],
  #[⟨969749543262931155, 78000390521198⟩],
  #[⟨969749543262931155, 78000390521198⟩],
  #[⟨969749543262931155, 78000390521198⟩],
  #[⟨969749543262931155, 78000390521198⟩],
  #[⟨969749543262931155, 78000390521198⟩],
  #[⟨969749543262931155, 78000390521198⟩],
  #[⟨969749543262931155, 78000390521198⟩],
  #[⟨969749543262931155, 78000390521198⟩],
  #[⟨969749543262931155, 78000390521198⟩]
]

def leafKind (k : Fin 35) : Fin 7 := (leafKinds[k.val]?).getD 0
def yRange (k : Fin 35) : ℚ × ℚ := (yRanges[k.val]?).getD (0,0)

def inputs (k : Fin 35) (i : ℕ) : RE :=
  if i < 11 then intervalRead 60 ((allInputs[k.val]?).getD #[]) i else RE.ofInt 60 0

def witnesses (k : Fin 35) : ℕ → RE := intervalRead 60 ((allWitnesses[k.val]?).getD #[])

def inputRange (k : Fin 35) (i : ℕ) : ℚ × ℚ :=
  if i = 0 then (28010/100000,28040/100000) else
  if i = 1 then (43450/100000,43472/100000) else
  if i = 2 then yRange k else if i < 9 then (-(1/10^8),1/10^8) else
  if i = 9 then ((multipliers (leafKind k)).1,(multipliers (leafKind k)).1) else
  if i = 10 then ((multipliers (leafKind k)).2,(multipliers (leafKind k)).2) else (0,0)

noncomputable def augment (env : ℕ → ℝ) (k : Fin 35) (i : ℕ) : ℝ :=
  if i = 9 then (multipliers (leafKind k)).1 else
  if i = 10 then (multipliers (leafKind k)).2 else env i

end Erdos513.Certificates.ThetaAngular

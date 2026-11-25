import Erdos513.Certificates.IntervalAnnotatedDAG
import Erdos513.Certificates.ThetaNewtonConstants

/-! Generated exact Newton certificate data. The generator is untrusted;
each proposed integer enclosure is checked by Lean's kernel. These arithmetic
claims are connected to the actual infinite jets in ThetaNewtonInfinite. -/

set_option maxRecDepth 300000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Erdos513.Certificates.ThetaNewton
open Erdos513.Certificates.IntervalKernel


def graphTable : Annotated.Table (Option Instr) :=
  (.branch 1262
    (.branch 631
      (.branch 315
        (.branch 157
          (.branch 78
            (.branch 39
              (.branch 19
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
                        (.leaf ((some (.add 5 3))))
                        (.branch 1
                          (.leaf ((some (.neg 3))))
                          (.leaf ((some (.add 5 7))))))))
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.inv 6 0))))
                        (.leaf ((some (.mul 8 9)))))
                      (.branch 1
                        (.leaf ((some (.integer 2))))
                        (.branch 1
                          (.leaf ((some (.mul 1 11))))
                          (.leaf ((some (.mul 12 9)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.integer 4))))
                        (.leaf ((some (.mul 1 14)))))
                      (.branch 1
                        (.leaf ((some (.pow 6 2))))
                        (.branch 1
                          (.leaf ((some (.inv 16 1))))
                          (.leaf ((some (.mul 15 17)))))))))
                (.branch 10
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.neg 5))))
                        (.leaf ((some (.add 3 19)))))
                      (.branch 1
                        (.leaf ((some (.mul 20 11))))
                        (.branch 1
                          (.leaf ((some (.mul 21 17))))
                          (.leaf ((some (.integer 3)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 5 23))))
                        (.leaf ((some (.neg 24)))))
                      (.branch 1
                        (.leaf ((some (.add 3 25))))
                        (.branch 1
                          (.leaf ((some (.mul 26 14))))
                          (.leaf ((some (.pow 6 3))))))))
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.inv 28 2))))
                        (.leaf ((some (.mul 27 29)))))
                      (.branch 1
                        (.leaf ((some (.neg 23))))
                        (.branch 1
                          (.leaf ((some (.add 5 31))))
                          (.leaf ((some (.mul 15 32)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 33 29))))
                        (.leaf ((some (.mul 10 0)))))
                      (.branch 1
                        (.leaf ((some (.mul 13 4))))
                        (.branch 1
                          (.leaf ((some (.neg 36))))
                          (.leaf ((some (.add 35 37))))))))))
              (.branch 19
                (.branch 9
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 10 4))))
                        (.leaf ((some (.mul 13 0)))))
                      (.branch 1
                        (.leaf ((some (.add 39 40))))
                        (.leaf ((some (.mul 3 38))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 4 41))))
                        (.leaf ((some (.neg 43)))))
                      (.branch 1
                        (.leaf ((some (.add 42 44))))
                        (.branch 1
                          (.leaf ((some (.mul 3 41))))
                          (.leaf ((some (.mul 4 38))))))))
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 46 47))))
                        (.leaf ((some (.mul 45 38)))))
                      (.branch 1
                        (.leaf ((some (.mul 48 41))))
                        (.branch 1
                          (.leaf ((some (.neg 50))))
                          (.leaf ((some (.add 49 51)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 45 41))))
                        (.leaf ((some (.mul 48 38)))))
                      (.branch 1
                        (.leaf ((some (.add 53 54))))
                        (.branch 1
                          (.leaf ((some (.mul 52 38))))
                          (.leaf ((some (.mul 55 41)))))))))
                (.branch 10
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.neg 57))))
                        (.leaf ((some (.add 56 58)))))
                      (.branch 1
                        (.leaf ((some (.mul 52 41))))
                        (.branch 1
                          (.leaf ((some (.mul 55 38))))
                          (.leaf ((some (.add 60 61)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 59 38))))
                        (.leaf ((some (.mul 62 41)))))
                      (.branch 1
                        (.leaf ((some (.neg 64))))
                        (.branch 1
                          (.leaf ((some (.add 63 65))))
                          (.leaf ((some (.mul 59 41))))))))
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 62 38))))
                        (.leaf ((some (.add 67 68)))))
                      (.branch 1
                        (.leaf ((some (.mul 66 38))))
                        (.branch 1
                          (.leaf ((some (.mul 69 41))))
                          (.leaf ((some (.neg 71)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 70 72))))
                        (.leaf ((some (.mul 66 41)))))
                      (.branch 1
                        (.leaf ((some (.mul 69 38))))
                        (.branch 1
                          (.leaf ((some (.add 74 75))))
                          (.leaf ((some (.mul 73 38)))))))))))
            (.branch 39
              (.branch 19
                (.branch 9
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 76 41))))
                        (.leaf ((some (.neg 78)))))
                      (.branch 1
                        (.leaf ((some (.add 77 79))))
                        (.leaf ((some (.mul 73 41))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 76 38))))
                        (.leaf ((some (.add 81 82)))))
                      (.branch 1
                        (.leaf ((some (.mul 80 38))))
                        (.branch 1
                          (.leaf ((some (.mul 83 41))))
                          (.leaf ((some (.neg 85))))))))
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 84 86))))
                        (.leaf ((some (.mul 80 41)))))
                      (.branch 1
                        (.leaf ((some (.mul 83 38))))
                        (.branch 1
                          (.leaf ((some (.add 88 89))))
                          (.leaf ((some (.mul 87 38)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 90 41))))
                        (.leaf ((some (.neg 92)))))
                      (.branch 1
                        (.leaf ((some (.add 91 93))))
                        (.branch 1
                          (.leaf ((some (.mul 87 41))))
                          (.leaf ((some (.mul 90 38)))))))))
                (.branch 10
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 95 96))))
                        (.leaf ((some (.mul 94 38)))))
                      (.branch 1
                        (.leaf ((some (.mul 97 41))))
                        (.branch 1
                          (.leaf ((some (.neg 99))))
                          (.leaf ((some (.add 98 100)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 94 41))))
                        (.leaf ((some (.mul 97 38)))))
                      (.branch 1
                        (.leaf ((some (.add 102 103))))
                        (.branch 1
                          (.leaf ((some (.mul 101 38))))
                          (.leaf ((some (.mul 104 41))))))))
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.neg 106))))
                        (.leaf ((some (.add 105 107)))))
                      (.branch 1
                        (.leaf ((some (.mul 101 41))))
                        (.branch 1
                          (.leaf ((some (.mul 104 38))))
                          (.leaf ((some (.add 109 110)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 108 38))))
                        (.leaf ((some (.mul 111 41)))))
                      (.branch 1
                        (.leaf ((some (.neg 113))))
                        (.branch 1
                          (.leaf ((some (.add 112 114))))
                          (.leaf ((some (.mul 108 41))))))))))
              (.branch 20
                (.branch 10
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 111 38))))
                        (.leaf ((some (.add 116 117)))))
                      (.branch 1
                        (.leaf ((some (.mul 115 38))))
                        (.branch 1
                          (.leaf ((some (.mul 118 41))))
                          (.leaf ((some (.neg 120)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 119 121))))
                        (.leaf ((some (.mul 115 41)))))
                      (.branch 1
                        (.leaf ((some (.mul 118 38))))
                        (.branch 1
                          (.leaf ((some (.add 123 124))))
                          (.leaf ((some (.mul 122 38))))))))
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 125 41))))
                        (.leaf ((some (.neg 127)))))
                      (.branch 1
                        (.leaf ((some (.add 126 128))))
                        (.branch 1
                          (.leaf ((some (.mul 122 41))))
                          (.leaf ((some (.mul 125 38)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 130 131))))
                        (.leaf ((some (.mul 129 38)))))
                      (.branch 1
                        (.leaf ((some (.mul 132 41))))
                        (.branch 1
                          (.leaf ((some (.neg 134))))
                          (.leaf ((some (.add 133 135)))))))))
                (.branch 10
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 129 41))))
                        (.leaf ((some (.mul 132 38)))))
                      (.branch 1
                        (.leaf ((some (.add 137 138))))
                        (.branch 1
                          (.leaf ((some (.mul 136 38))))
                          (.leaf ((some (.mul 139 41)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.neg 141))))
                        (.leaf ((some (.add 140 142)))))
                      (.branch 1
                        (.leaf ((some (.mul 136 41))))
                        (.branch 1
                          (.leaf ((some (.mul 139 38))))
                          (.leaf ((some (.add 144 145))))))))
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 143 38))))
                        (.leaf ((some (.mul 146 41)))))
                      (.branch 1
                        (.leaf ((some (.neg 148))))
                        (.branch 1
                          (.leaf ((some (.add 147 149))))
                          (.leaf ((some (.mul 143 41)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 146 38))))
                        (.leaf ((some (.add 151 152)))))
                      (.branch 1
                        (.leaf ((some (.mul 150 38))))
                        (.branch 1
                          (.leaf ((some (.mul 153 41))))
                          (.leaf ((some (.neg 155))))))))))))
          (.branch 79
            (.branch 39
              (.branch 19
                (.branch 9
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 154 156))))
                        (.leaf ((some (.mul 150 41)))))
                      (.branch 1
                        (.leaf ((some (.mul 153 38))))
                        (.leaf ((some (.add 158 159))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 157 38))))
                        (.leaf ((some (.mul 160 41)))))
                      (.branch 1
                        (.leaf ((some (.neg 162))))
                        (.branch 1
                          (.leaf ((some (.add 161 163))))
                          (.leaf ((some (.mul 157 41))))))))
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 160 38))))
                        (.leaf ((some (.add 165 166)))))
                      (.branch 1
                        (.leaf ((some (.mul 164 38))))
                        (.branch 1
                          (.leaf ((some (.mul 167 41))))
                          (.leaf ((some (.neg 169)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 168 170))))
                        (.leaf ((some (.mul 164 41)))))
                      (.branch 1
                        (.leaf ((some (.mul 167 38))))
                        (.branch 1
                          (.leaf ((some (.add 172 173))))
                          (.leaf ((some (.mul 171 38)))))))))
                (.branch 10
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 174 41))))
                        (.leaf ((some (.neg 176)))))
                      (.branch 1
                        (.leaf ((some (.add 175 177))))
                        (.branch 1
                          (.leaf ((some (.mul 171 41))))
                          (.leaf ((some (.mul 174 38)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 179 180))))
                        (.leaf ((some (.mul 178 38)))))
                      (.branch 1
                        (.leaf ((some (.mul 181 41))))
                        (.branch 1
                          (.leaf ((some (.neg 183))))
                          (.leaf ((some (.add 182 184))))))))
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 178 41))))
                        (.leaf ((some (.mul 181 38)))))
                      (.branch 1
                        (.leaf ((some (.add 186 187))))
                        (.branch 1
                          (.leaf ((some (.mul 185 38))))
                          (.leaf ((some (.mul 188 41)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.neg 190))))
                        (.leaf ((some (.add 189 191)))))
                      (.branch 1
                        (.leaf ((some (.mul 185 41))))
                        (.branch 1
                          (.leaf ((some (.mul 188 38))))
                          (.leaf ((some (.add 193 194))))))))))
              (.branch 20
                (.branch 10
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 192 38))))
                        (.leaf ((some (.mul 195 41)))))
                      (.branch 1
                        (.leaf ((some (.neg 197))))
                        (.branch 1
                          (.leaf ((some (.add 196 198))))
                          (.leaf ((some (.mul 192 41)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 195 38))))
                        (.leaf ((some (.add 200 201)))))
                      (.branch 1
                        (.leaf ((some (.mul 199 38))))
                        (.branch 1
                          (.leaf ((some (.mul 202 41))))
                          (.leaf ((some (.neg 204))))))))
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 203 205))))
                        (.leaf ((some (.mul 199 41)))))
                      (.branch 1
                        (.leaf ((some (.mul 202 38))))
                        (.branch 1
                          (.leaf ((some (.add 207 208))))
                          (.leaf ((some (.mul 206 38)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 209 41))))
                        (.leaf ((some (.neg 211)))))
                      (.branch 1
                        (.leaf ((some (.add 210 212))))
                        (.branch 1
                          (.leaf ((some (.mul 206 41))))
                          (.leaf ((some (.mul 209 38)))))))))
                (.branch 10
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 214 215))))
                        (.leaf ((some (.mul 213 38)))))
                      (.branch 1
                        (.leaf ((some (.mul 216 41))))
                        (.branch 1
                          (.leaf ((some (.neg 218))))
                          (.leaf ((some (.add 217 219)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 213 41))))
                        (.leaf ((some (.mul 216 38)))))
                      (.branch 1
                        (.leaf ((some (.add 221 222))))
                        (.branch 1
                          (.leaf ((some (.mul 220 38))))
                          (.leaf ((some (.mul 223 41))))))))
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.neg 225))))
                        (.leaf ((some (.add 224 226)))))
                      (.branch 1
                        (.leaf ((some (.mul 220 41))))
                        (.branch 1
                          (.leaf ((some (.mul 223 38))))
                          (.leaf ((some (.add 228 229)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 227 38))))
                        (.leaf ((some (.mul 230 41)))))
                      (.branch 1
                        (.leaf ((some (.neg 232))))
                        (.branch 1
                          (.leaf ((some (.add 231 233))))
                          (.leaf ((some (.mul 227 41)))))))))))
            (.branch 39
              (.branch 19
                (.branch 9
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 230 38))))
                        (.leaf ((some (.add 235 236)))))
                      (.branch 1
                        (.leaf ((some (.mul 234 38))))
                        (.leaf ((some (.mul 237 41))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.neg 239))))
                        (.leaf ((some (.add 238 240)))))
                      (.branch 1
                        (.leaf ((some (.mul 234 41))))
                        (.branch 1
                          (.leaf ((some (.mul 237 38))))
                          (.leaf ((some (.add 242 243))))))))
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 241 38))))
                        (.leaf ((some (.mul 244 41)))))
                      (.branch 1
                        (.leaf ((some (.neg 246))))
                        (.branch 1
                          (.leaf ((some (.add 245 247))))
                          (.leaf ((some (.mul 241 41)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 244 38))))
                        (.leaf ((some (.add 249 250)))))
                      (.branch 1
                        (.leaf ((some (.mul 248 38))))
                        (.branch 1
                          (.leaf ((some (.mul 251 41))))
                          (.leaf ((some (.neg 253)))))))))
                (.branch 10
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 252 254))))
                        (.leaf ((some (.mul 248 41)))))
                      (.branch 1
                        (.leaf ((some (.mul 251 38))))
                        (.branch 1
                          (.leaf ((some (.add 256 257))))
                          (.leaf ((some (.mul 255 38)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 258 41))))
                        (.leaf ((some (.neg 260)))))
                      (.branch 1
                        (.leaf ((some (.add 259 261))))
                        (.branch 1
                          (.leaf ((some (.mul 255 41))))
                          (.leaf ((some (.mul 258 38))))))))
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 263 264))))
                        (.leaf ((some (.mul 262 38)))))
                      (.branch 1
                        (.leaf ((some (.mul 265 41))))
                        (.branch 1
                          (.leaf ((some (.neg 267))))
                          (.leaf ((some (.add 266 268)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 262 41))))
                        (.leaf ((some (.mul 265 38)))))
                      (.branch 1
                        (.leaf ((some (.add 270 271))))
                        (.branch 1
                          (.leaf ((some (.mul 269 38))))
                          (.leaf ((some (.mul 272 41))))))))))
              (.branch 20
                (.branch 10
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.neg 274))))
                        (.leaf ((some (.add 273 275)))))
                      (.branch 1
                        (.leaf ((some (.mul 269 41))))
                        (.branch 1
                          (.leaf ((some (.mul 272 38))))
                          (.leaf ((some (.add 277 278)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 276 38))))
                        (.leaf ((some (.mul 279 41)))))
                      (.branch 1
                        (.leaf ((some (.neg 281))))
                        (.branch 1
                          (.leaf ((some (.add 280 282))))
                          (.leaf ((some (.mul 276 41))))))))
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 279 38))))
                        (.leaf ((some (.add 284 285)))))
                      (.branch 1
                        (.leaf ((some (.mul 283 38))))
                        (.branch 1
                          (.leaf ((some (.mul 286 41))))
                          (.leaf ((some (.neg 288)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 287 289))))
                        (.leaf ((some (.mul 283 41)))))
                      (.branch 1
                        (.leaf ((some (.mul 286 38))))
                        (.branch 1
                          (.leaf ((some (.add 291 292))))
                          (.leaf ((some (.mul 290 38)))))))))
                (.branch 10
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 293 41))))
                        (.leaf ((some (.neg 295)))))
                      (.branch 1
                        (.leaf ((some (.add 294 296))))
                        (.branch 1
                          (.leaf ((some (.mul 290 41))))
                          (.leaf ((some (.mul 293 38)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 298 299))))
                        (.leaf ((some (.mul 297 38)))))
                      (.branch 1
                        (.leaf ((some (.mul 300 41))))
                        (.branch 1
                          (.leaf ((some (.neg 302))))
                          (.leaf ((some (.add 301 303))))))))
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 297 41))))
                        (.leaf ((some (.mul 300 38)))))
                      (.branch 1
                        (.leaf ((some (.add 305 306))))
                        (.branch 1
                          (.leaf ((some (.mul 304 38))))
                          (.leaf ((some (.mul 307 41)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.neg 309))))
                        (.leaf ((some (.add 308 310)))))
                      (.branch 1
                        (.leaf ((some (.mul 304 41))))
                        (.branch 1
                          (.leaf ((some (.mul 307 38))))
                          (.leaf ((some (.add 312 313)))))))))))))
        (.branch 158
          (.branch 79
            (.branch 39
              (.branch 19
                (.branch 9
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 311 38))))
                        (.leaf ((some (.mul 314 41)))))
                      (.branch 1
                        (.leaf ((some (.neg 316))))
                        (.leaf ((some (.add 315 317))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 311 41))))
                        (.leaf ((some (.mul 314 38)))))
                      (.branch 1
                        (.leaf ((some (.add 319 320))))
                        (.branch 1
                          (.leaf ((some (.mul 318 38))))
                          (.leaf ((some (.mul 321 41))))))))
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.neg 323))))
                        (.leaf ((some (.add 322 324)))))
                      (.branch 1
                        (.leaf ((some (.mul 318 41))))
                        (.branch 1
                          (.leaf ((some (.mul 321 38))))
                          (.leaf ((some (.add 326 327)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 325 38))))
                        (.leaf ((some (.mul 328 41)))))
                      (.branch 1
                        (.leaf ((some (.neg 330))))
                        (.branch 1
                          (.leaf ((some (.add 329 331))))
                          (.leaf ((some (.mul 325 41)))))))))
                (.branch 10
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 328 38))))
                        (.leaf ((some (.add 333 334)))))
                      (.branch 1
                        (.leaf ((some (.mul 332 38))))
                        (.branch 1
                          (.leaf ((some (.mul 335 41))))
                          (.leaf ((some (.neg 337)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 336 338))))
                        (.leaf ((some (.mul 332 41)))))
                      (.branch 1
                        (.leaf ((some (.mul 335 38))))
                        (.branch 1
                          (.leaf ((some (.add 340 341))))
                          (.leaf ((some (.mul 339 38))))))))
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 342 41))))
                        (.leaf ((some (.neg 344)))))
                      (.branch 1
                        (.leaf ((some (.add 343 345))))
                        (.branch 1
                          (.leaf ((some (.mul 339 41))))
                          (.leaf ((some (.mul 342 38)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 347 348))))
                        (.leaf ((some (.mul 346 38)))))
                      (.branch 1
                        (.leaf ((some (.mul 349 41))))
                        (.branch 1
                          (.leaf ((some (.neg 351))))
                          (.leaf ((some (.add 350 352))))))))))
              (.branch 20
                (.branch 10
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 346 41))))
                        (.leaf ((some (.mul 349 38)))))
                      (.branch 1
                        (.leaf ((some (.add 354 355))))
                        (.branch 1
                          (.leaf ((some (.mul 353 38))))
                          (.leaf ((some (.mul 356 41)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.neg 358))))
                        (.leaf ((some (.add 357 359)))))
                      (.branch 1
                        (.leaf ((some (.mul 353 41))))
                        (.branch 1
                          (.leaf ((some (.mul 356 38))))
                          (.leaf ((some (.add 361 362))))))))
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 360 38))))
                        (.leaf ((some (.mul 363 41)))))
                      (.branch 1
                        (.leaf ((some (.neg 365))))
                        (.branch 1
                          (.leaf ((some (.add 364 366))))
                          (.leaf ((some (.mul 360 41)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 363 38))))
                        (.leaf ((some (.add 368 369)))))
                      (.branch 1
                        (.leaf ((some (.mul 367 38))))
                        (.branch 1
                          (.leaf ((some (.mul 370 41))))
                          (.leaf ((some (.neg 372)))))))))
                (.branch 10
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 371 373))))
                        (.leaf ((some (.mul 367 41)))))
                      (.branch 1
                        (.leaf ((some (.mul 370 38))))
                        (.branch 1
                          (.leaf ((some (.add 375 376))))
                          (.leaf ((some (.mul 374 38)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 377 41))))
                        (.leaf ((some (.neg 379)))))
                      (.branch 1
                        (.leaf ((some (.add 378 380))))
                        (.branch 1
                          (.leaf ((some (.mul 374 41))))
                          (.leaf ((some (.mul 377 38))))))))
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 382 383))))
                        (.leaf ((some (.mul 381 38)))))
                      (.branch 1
                        (.leaf ((some (.mul 384 41))))
                        (.branch 1
                          (.leaf ((some (.neg 386))))
                          (.leaf ((some (.add 385 387)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 381 41))))
                        (.leaf ((some (.mul 384 38)))))
                      (.branch 1
                        (.leaf ((some (.add 389 390))))
                        (.branch 1
                          (.leaf ((some (.mul 388 38))))
                          (.leaf ((some (.mul 391 41)))))))))))
            (.branch 39
              (.branch 19
                (.branch 9
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.neg 393))))
                        (.leaf ((some (.add 392 394)))))
                      (.branch 1
                        (.leaf ((some (.mul 388 41))))
                        (.leaf ((some (.mul 391 38))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 396 397))))
                        (.leaf ((some (.mul 395 38)))))
                      (.branch 1
                        (.leaf ((some (.mul 398 41))))
                        (.branch 1
                          (.leaf ((some (.neg 400))))
                          (.leaf ((some (.add 399 401))))))))
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 395 41))))
                        (.leaf ((some (.mul 398 38)))))
                      (.branch 1
                        (.leaf ((some (.add 403 404))))
                        (.branch 1
                          (.leaf ((some (.mul 402 38))))
                          (.leaf ((some (.mul 405 41)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.neg 407))))
                        (.leaf ((some (.add 406 408)))))
                      (.branch 1
                        (.leaf ((some (.mul 402 41))))
                        (.branch 1
                          (.leaf ((some (.mul 405 38))))
                          (.leaf ((some (.add 410 411)))))))))
                (.branch 10
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 409 38))))
                        (.leaf ((some (.mul 412 41)))))
                      (.branch 1
                        (.leaf ((some (.neg 414))))
                        (.branch 1
                          (.leaf ((some (.add 413 415))))
                          (.leaf ((some (.mul 409 41)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 412 38))))
                        (.leaf ((some (.add 417 418)))))
                      (.branch 1
                        (.leaf ((some (.mul 416 38))))
                        (.branch 1
                          (.leaf ((some (.mul 419 41))))
                          (.leaf ((some (.neg 421))))))))
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 420 422))))
                        (.leaf ((some (.mul 416 41)))))
                      (.branch 1
                        (.leaf ((some (.mul 419 38))))
                        (.branch 1
                          (.leaf ((some (.add 424 425))))
                          (.leaf ((some (.mul 423 38)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 426 41))))
                        (.leaf ((some (.neg 428)))))
                      (.branch 1
                        (.leaf ((some (.add 427 429))))
                        (.branch 1
                          (.leaf ((some (.mul 423 41))))
                          (.leaf ((some (.mul 426 38))))))))))
              (.branch 20
                (.branch 10
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 431 432))))
                        (.leaf ((some (.mul 430 38)))))
                      (.branch 1
                        (.leaf ((some (.mul 433 41))))
                        (.branch 1
                          (.leaf ((some (.neg 435))))
                          (.leaf ((some (.add 434 436)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 430 41))))
                        (.leaf ((some (.mul 433 38)))))
                      (.branch 1
                        (.leaf ((some (.add 438 439))))
                        (.branch 1
                          (.leaf ((some (.mul 437 38))))
                          (.leaf ((some (.mul 440 41))))))))
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.neg 442))))
                        (.leaf ((some (.add 441 443)))))
                      (.branch 1
                        (.leaf ((some (.mul 437 41))))
                        (.branch 1
                          (.leaf ((some (.mul 440 38))))
                          (.leaf ((some (.add 445 446)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 444 38))))
                        (.leaf ((some (.mul 447 41)))))
                      (.branch 1
                        (.leaf ((some (.neg 449))))
                        (.branch 1
                          (.leaf ((some (.add 448 450))))
                          (.leaf ((some (.mul 444 41)))))))))
                (.branch 10
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 447 38))))
                        (.leaf ((some (.add 452 453)))))
                      (.branch 1
                        (.leaf ((some (.mul 451 38))))
                        (.branch 1
                          (.leaf ((some (.mul 454 41))))
                          (.leaf ((some (.neg 456)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 455 457))))
                        (.leaf ((some (.mul 451 41)))))
                      (.branch 1
                        (.leaf ((some (.mul 454 38))))
                        (.branch 1
                          (.leaf ((some (.add 459 460))))
                          (.leaf ((some (.mul 458 38))))))))
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 461 41))))
                        (.leaf ((some (.neg 463)))))
                      (.branch 1
                        (.leaf ((some (.add 462 464))))
                        (.branch 1
                          (.leaf ((some (.mul 458 41))))
                          (.leaf ((some (.mul 461 38)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 466 467))))
                        (.leaf ((some (.mul 465 38)))))
                      (.branch 1
                        (.leaf ((some (.mul 468 41))))
                        (.branch 1
                          (.leaf ((some (.neg 470))))
                          (.leaf ((some (.add 469 471))))))))))))
          (.branch 79
            (.branch 39
              (.branch 19
                (.branch 9
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 465 41))))
                        (.leaf ((some (.mul 468 38)))))
                      (.branch 1
                        (.leaf ((some (.add 473 474))))
                        (.leaf ((some (.mul 472 38))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 475 41))))
                        (.leaf ((some (.neg 477)))))
                      (.branch 1
                        (.leaf ((some (.add 476 478))))
                        (.branch 1
                          (.leaf ((some (.mul 472 41))))
                          (.leaf ((some (.mul 475 38))))))))
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 480 481))))
                        (.leaf ((some (.mul 479 38)))))
                      (.branch 1
                        (.leaf ((some (.mul 482 41))))
                        (.branch 1
                          (.leaf ((some (.neg 484))))
                          (.leaf ((some (.add 483 485)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 479 41))))
                        (.leaf ((some (.mul 482 38)))))
                      (.branch 1
                        (.leaf ((some (.add 487 488))))
                        (.branch 1
                          (.leaf ((some (.mul 486 38))))
                          (.leaf ((some (.mul 489 41)))))))))
                (.branch 10
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.neg 491))))
                        (.leaf ((some (.add 490 492)))))
                      (.branch 1
                        (.leaf ((some (.mul 486 41))))
                        (.branch 1
                          (.leaf ((some (.mul 489 38))))
                          (.leaf ((some (.add 494 495)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 493 38))))
                        (.leaf ((some (.mul 496 41)))))
                      (.branch 1
                        (.leaf ((some (.neg 498))))
                        (.branch 1
                          (.leaf ((some (.add 497 499))))
                          (.leaf ((some (.mul 493 41))))))))
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 496 38))))
                        (.leaf ((some (.add 501 502)))))
                      (.branch 1
                        (.leaf ((some (.mul 3 14))))
                        (.branch 1
                          (.leaf ((some (.add 504 31))))
                          (.leaf ((some (.neg 11)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 504 506))))
                        (.leaf ((some (.mul 507 505)))))
                      (.branch 1
                        (.leaf ((some (.add 508 7))))
                        (.branch 1
                          (.leaf ((some (.mul 505 14))))
                          (.leaf ((some (.mul 507 14))))))))))
              (.branch 20
                (.branch 10
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 510 511))))
                        (.leaf ((some (.neg 4)))))
                      (.branch 1
                        (.leaf ((some (.add 512 513))))
                        (.branch 1
                          (.leaf ((some (.integer 8))))
                          (.leaf ((some (.mul 14 515)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 507 4))))
                        (.leaf ((some (.add 516 517)))))
                      (.branch 1
                        (.leaf ((some (.add 518 513))))
                        (.branch 1
                          (.leaf ((some (.mul 507 509))))
                          (.leaf ((some (.neg 505))))))))
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 520 521))))
                        (.leaf ((some (.mul 509 14)))))
                      (.branch 1
                        (.leaf ((some (.mul 507 514))))
                        (.branch 1
                          (.leaf ((some (.add 523 524))))
                          (.leaf ((some (.neg 14)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 525 526))))
                        (.leaf ((some (.mul 514 515)))))
                      (.branch 1
                        (.leaf ((some (.mul 507 519))))
                        (.branch 1
                          (.leaf ((some (.add 528 529))))
                          (.leaf ((some (.add 530 513)))))))))
                (.branch 10
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 507 522))))
                        (.leaf ((some (.neg 509)))))
                      (.branch 1
                        (.leaf ((some (.add 532 533))))
                        (.branch 1
                          (.leaf ((some (.mul 522 14))))
                          (.leaf ((some (.mul 507 527)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 535 536))))
                        (.leaf ((some (.neg 514)))))
                      (.branch 1
                        (.leaf ((some (.add 537 538))))
                        (.branch 1
                          (.leaf ((some (.mul 527 515))))
                          (.leaf ((some (.mul 507 531))))))))
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 540 541))))
                        (.leaf ((some (.neg 519)))))
                      (.branch 1
                        (.leaf ((some (.add 542 543))))
                        (.branch 1
                          (.leaf ((some (.mul 507 534))))
                          (.leaf ((some (.neg 522)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 545 546))))
                        (.leaf ((some (.mul 534 14)))))
                      (.branch 1
                        (.leaf ((some (.mul 507 539))))
                        (.branch 1
                          (.leaf ((some (.add 548 549))))
                          (.leaf ((some (.neg 527)))))))))))
            (.branch 39
              (.branch 19
                (.branch 9
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 550 551))))
                        (.leaf ((some (.mul 539 515)))))
                      (.branch 1
                        (.leaf ((some (.mul 507 544))))
                        (.leaf ((some (.add 553 554))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.neg 531))))
                        (.leaf ((some (.add 555 556)))))
                      (.branch 1
                        (.leaf ((some (.mul 507 547))))
                        (.branch 1
                          (.leaf ((some (.neg 534))))
                          (.leaf ((some (.add 558 559))))))))
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 547 14))))
                        (.leaf ((some (.mul 507 552)))))
                      (.branch 1
                        (.leaf ((some (.add 561 562))))
                        (.branch 1
                          (.leaf ((some (.neg 539))))
                          (.leaf ((some (.add 563 564)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 552 515))))
                        (.leaf ((some (.mul 507 557)))))
                      (.branch 1
                        (.leaf ((some (.add 566 567))))
                        (.branch 1
                          (.leaf ((some (.neg 544))))
                          (.leaf ((some (.add 568 569)))))))))
                (.branch 10
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 507 560))))
                        (.leaf ((some (.neg 547)))))
                      (.branch 1
                        (.leaf ((some (.add 571 572))))
                        (.branch 1
                          (.leaf ((some (.mul 560 14))))
                          (.leaf ((some (.mul 507 565)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 574 575))))
                        (.leaf ((some (.neg 552)))))
                      (.branch 1
                        (.leaf ((some (.add 576 577))))
                        (.branch 1
                          (.leaf ((some (.mul 565 515))))
                          (.leaf ((some (.mul 507 570))))))))
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 579 580))))
                        (.leaf ((some (.neg 557)))))
                      (.branch 1
                        (.leaf ((some (.add 581 582))))
                        (.branch 1
                          (.leaf ((some (.mul 507 573))))
                          (.leaf ((some (.neg 560)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 584 585))))
                        (.leaf ((some (.mul 573 14)))))
                      (.branch 1
                        (.leaf ((some (.mul 507 578))))
                        (.branch 1
                          (.leaf ((some (.add 587 588))))
                          (.leaf ((some (.neg 565))))))))))
              (.branch 20
                (.branch 10
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 589 590))))
                        (.leaf ((some (.mul 578 515)))))
                      (.branch 1
                        (.leaf ((some (.mul 507 583))))
                        (.branch 1
                          (.leaf ((some (.add 592 593))))
                          (.leaf ((some (.neg 570)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 594 595))))
                        (.leaf ((some (.mul 507 586)))))
                      (.branch 1
                        (.leaf ((some (.neg 573))))
                        (.branch 1
                          (.leaf ((some (.add 597 598))))
                          (.leaf ((some (.mul 586 14))))))))
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 507 591))))
                        (.leaf ((some (.add 600 601)))))
                      (.branch 1
                        (.leaf ((some (.neg 578))))
                        (.branch 1
                          (.leaf ((some (.add 602 603))))
                          (.leaf ((some (.mul 591 515)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 507 596))))
                        (.leaf ((some (.add 605 606)))))
                      (.branch 1
                        (.leaf ((some (.neg 583))))
                        (.branch 1
                          (.leaf ((some (.add 607 608))))
                          (.leaf ((some (.mul 507 599)))))))))
                (.branch 10
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.neg 586))))
                        (.leaf ((some (.add 610 611)))))
                      (.branch 1
                        (.leaf ((some (.mul 599 14))))
                        (.branch 1
                          (.leaf ((some (.mul 507 604))))
                          (.leaf ((some (.add 613 614)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.neg 591))))
                        (.leaf ((some (.add 615 616)))))
                      (.branch 1
                        (.leaf ((some (.mul 604 515))))
                        (.branch 1
                          (.leaf ((some (.mul 507 609))))
                          (.leaf ((some (.add 618 619))))))))
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.neg 596))))
                        (.leaf ((some (.add 620 621)))))
                      (.branch 1
                        (.leaf ((some (.mul 507 612))))
                        (.branch 1
                          (.leaf ((some (.neg 599))))
                          (.leaf ((some (.add 623 624)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 612 14))))
                        (.leaf ((some (.mul 507 617)))))
                      (.branch 1
                        (.leaf ((some (.add 626 627))))
                        (.branch 1
                          (.leaf ((some (.neg 604))))
                          (.leaf ((some (.add 628 629))))))))))))))
      (.branch 315
        (.branch 157
          (.branch 78
            (.branch 39
              (.branch 19
                (.branch 9
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 617 515))))
                        (.leaf ((some (.mul 507 622)))))
                      (.branch 1
                        (.leaf ((some (.add 631 632))))
                        (.leaf ((some (.neg 609))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 633 634))))
                        (.leaf ((some (.mul 3 3)))))
                      (.branch 1
                        (.leaf ((some (.mul 3 636))))
                        (.branch 1
                          (.leaf ((some (.mul 4 4))))
                          (.leaf ((some (.neg 638))))))))
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 637 639))))
                        (.leaf ((some (.mul 3 4)))))
                      (.branch 1
                        (.leaf ((some (.mul 4 636))))
                        (.branch 1
                          (.leaf ((some (.add 641 642))))
                          (.leaf ((some (.add 4 640)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 4 643))))
                        (.leaf ((some (.mul 505 3)))))
                      (.branch 1
                        (.leaf ((some (.mul 45 646))))
                        (.branch 1
                          (.leaf ((some (.mul 48 4))))
                          (.leaf ((some (.neg 648)))))))))
                (.branch 10
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 647 649))))
                        (.leaf ((some (.mul 45 4)))))
                      (.branch 1
                        (.leaf ((some (.mul 48 646))))
                        (.branch 1
                          (.leaf ((some (.add 651 652))))
                          (.leaf ((some (.add 644 650)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 645 653))))
                        (.leaf ((some (.mul 509 3)))))
                      (.branch 1
                        (.leaf ((some (.mul 59 656))))
                        (.branch 1
                          (.leaf ((some (.mul 62 4))))
                          (.leaf ((some (.neg 658))))))))
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 657 659))))
                        (.leaf ((some (.mul 59 4)))))
                      (.branch 1
                        (.leaf ((some (.mul 62 656))))
                        (.branch 1
                          (.leaf ((some (.add 661 662))))
                          (.leaf ((some (.add 654 660)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 655 663))))
                        (.leaf ((some (.mul 522 3)))))
                      (.branch 1
                        (.leaf ((some (.mul 80 666))))
                        (.branch 1
                          (.leaf ((some (.mul 83 4))))
                          (.leaf ((some (.neg 668))))))))))
              (.branch 19
                (.branch 9
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 667 669))))
                        (.leaf ((some (.mul 80 4)))))
                      (.branch 1
                        (.leaf ((some (.mul 83 666))))
                        (.leaf ((some (.add 671 672))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 664 670))))
                        (.leaf ((some (.add 665 673)))))
                      (.branch 1
                        (.leaf ((some (.mul 534 3))))
                        (.branch 1
                          (.leaf ((some (.mul 108 676))))
                          (.leaf ((some (.mul 111 4))))))))
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.neg 678))))
                        (.leaf ((some (.add 677 679)))))
                      (.branch 1
                        (.leaf ((some (.mul 108 4))))
                        (.branch 1
                          (.leaf ((some (.mul 111 676))))
                          (.leaf ((some (.add 681 682)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 674 680))))
                        (.leaf ((some (.add 675 683)))))
                      (.branch 1
                        (.leaf ((some (.mul 547 3))))
                        (.branch 1
                          (.leaf ((some (.mul 143 686))))
                          (.leaf ((some (.mul 146 4)))))))))
                (.branch 10
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.neg 688))))
                        (.leaf ((some (.add 687 689)))))
                      (.branch 1
                        (.leaf ((some (.mul 143 4))))
                        (.branch 1
                          (.leaf ((some (.mul 146 686))))
                          (.leaf ((some (.add 691 692)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 684 690))))
                        (.leaf ((some (.add 685 693)))))
                      (.branch 1
                        (.leaf ((some (.mul 560 3))))
                        (.branch 1
                          (.leaf ((some (.mul 185 696))))
                          (.leaf ((some (.mul 188 4))))))))
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.neg 698))))
                        (.leaf ((some (.add 697 699)))))
                      (.branch 1
                        (.leaf ((some (.mul 185 4))))
                        (.branch 1
                          (.leaf ((some (.mul 188 696))))
                          (.leaf ((some (.add 701 702)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 694 700))))
                        (.leaf ((some (.add 695 703)))))
                      (.branch 1
                        (.leaf ((some (.mul 573 3))))
                        (.branch 1
                          (.leaf ((some (.mul 234 706))))
                          (.leaf ((some (.mul 237 4)))))))))))
            (.branch 39
              (.branch 19
                (.branch 9
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.neg 708))))
                        (.leaf ((some (.add 707 709)))))
                      (.branch 1
                        (.leaf ((some (.mul 234 4))))
                        (.leaf ((some (.mul 237 706))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 711 712))))
                        (.leaf ((some (.add 704 710)))))
                      (.branch 1
                        (.leaf ((some (.add 705 713))))
                        (.branch 1
                          (.leaf ((some (.mul 586 3))))
                          (.leaf ((some (.mul 290 716))))))))
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 293 4))))
                        (.leaf ((some (.neg 718)))))
                      (.branch 1
                        (.leaf ((some (.add 717 719))))
                        (.branch 1
                          (.leaf ((some (.mul 290 4))))
                          (.leaf ((some (.mul 293 716)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 721 722))))
                        (.leaf ((some (.add 714 720)))))
                      (.branch 1
                        (.leaf ((some (.add 715 723))))
                        (.branch 1
                          (.leaf ((some (.mul 599 3))))
                          (.leaf ((some (.mul 353 726)))))))))
                (.branch 10
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 356 4))))
                        (.leaf ((some (.neg 728)))))
                      (.branch 1
                        (.leaf ((some (.add 727 729))))
                        (.branch 1
                          (.leaf ((some (.mul 353 4))))
                          (.leaf ((some (.mul 356 726)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 731 732))))
                        (.leaf ((some (.add 724 730)))))
                      (.branch 1
                        (.leaf ((some (.add 725 733))))
                        (.branch 1
                          (.leaf ((some (.mul 612 3))))
                          (.leaf ((some (.mul 423 736))))))))
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 426 4))))
                        (.leaf ((some (.neg 738)))))
                      (.branch 1
                        (.leaf ((some (.add 737 739))))
                        (.branch 1
                          (.leaf ((some (.mul 423 4))))
                          (.leaf ((some (.mul 426 736)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 741 742))))
                        (.leaf ((some (.add 734 740)))))
                      (.branch 1
                        (.leaf ((some (.add 735 743))))
                        (.branch 1
                          (.leaf ((some (.mul 625 3))))
                          (.leaf ((some (.mul 500 746))))))))))
              (.branch 20
                (.branch 10
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 503 4))))
                        (.leaf ((some (.neg 748)))))
                      (.branch 1
                        (.leaf ((some (.add 747 749))))
                        (.branch 1
                          (.leaf ((some (.mul 500 4))))
                          (.leaf ((some (.mul 503 746)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 751 752))))
                        (.leaf ((some (.add 744 750)))))
                      (.branch 1
                        (.leaf ((some (.add 745 753))))
                        (.branch 1
                          (.leaf ((some (.input 3))))
                          (.leaf ((some (.add 754 756))))))))
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.input 4))))
                        (.leaf ((some (.add 755 758)))))
                      (.branch 1
                        (.leaf ((some (.mul 3 641))))
                        (.branch 1
                          (.leaf ((some (.add 760 639))))
                          (.leaf ((some (.mul 4 641)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 641 762))))
                        (.leaf ((some (.add 4 761)))))
                      (.branch 1
                        (.leaf ((some (.add 4 763))))
                        (.branch 1
                          (.leaf ((some (.mul 3 646))))
                          (.leaf ((some (.add 766 639)))))))))
                (.branch 10
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 4 646))))
                        (.leaf ((some (.add 641 768)))))
                      (.branch 1
                        (.leaf ((some (.add 764 767))))
                        (.branch 1
                          (.leaf ((some (.add 765 769))))
                          (.leaf ((some (.mul 509 23)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 52 772))))
                        (.leaf ((some (.mul 55 4)))))
                      (.branch 1
                        (.leaf ((some (.neg 774))))
                        (.branch 1
                          (.leaf ((some (.add 773 775))))
                          (.leaf ((some (.mul 52 4))))))))
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 55 772))))
                        (.leaf ((some (.add 777 778)))))
                      (.branch 1
                        (.leaf ((some (.add 770 776))))
                        (.branch 1
                          (.leaf ((some (.add 771 779))))
                          (.leaf ((some (.integer 6)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 522 782))))
                        (.leaf ((some (.mul 73 783)))))
                      (.branch 1
                        (.leaf ((some (.mul 76 4))))
                        (.branch 1
                          (.leaf ((some (.neg 785))))
                          (.leaf ((some (.add 784 786))))))))))))
          (.branch 79
            (.branch 39
              (.branch 19
                (.branch 9
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 73 4))))
                        (.leaf ((some (.mul 76 783)))))
                      (.branch 1
                        (.leaf ((some (.add 788 789))))
                        (.leaf ((some (.add 780 787))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 781 790))))
                        (.leaf ((some (.integer 10)))))
                      (.branch 1
                        (.leaf ((some (.mul 534 793))))
                        (.branch 1
                          (.leaf ((some (.mul 101 794))))
                          (.leaf ((some (.mul 104 4))))))))
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.neg 796))))
                        (.leaf ((some (.add 795 797)))))
                      (.branch 1
                        (.leaf ((some (.mul 101 4))))
                        (.branch 1
                          (.leaf ((some (.mul 104 794))))
                          (.leaf ((some (.add 799 800)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 791 798))))
                        (.leaf ((some (.add 792 801)))))
                      (.branch 1
                        (.leaf ((some (.integer 15))))
                        (.branch 1
                          (.leaf ((some (.mul 547 804))))
                          (.leaf ((some (.mul 136 805)))))))))
                (.branch 10
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 139 4))))
                        (.leaf ((some (.neg 807)))))
                      (.branch 1
                        (.leaf ((some (.add 806 808))))
                        (.branch 1
                          (.leaf ((some (.mul 136 4))))
                          (.leaf ((some (.mul 139 805)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 810 811))))
                        (.leaf ((some (.add 802 809)))))
                      (.branch 1
                        (.leaf ((some (.add 803 812))))
                        (.branch 1
                          (.leaf ((some (.integer 21))))
                          (.leaf ((some (.mul 560 815))))))))
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 178 816))))
                        (.leaf ((some (.mul 181 4)))))
                      (.branch 1
                        (.leaf ((some (.neg 818))))
                        (.branch 1
                          (.leaf ((some (.add 817 819))))
                          (.leaf ((some (.mul 178 4)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 181 816))))
                        (.leaf ((some (.add 821 822)))))
                      (.branch 1
                        (.leaf ((some (.add 813 820))))
                        (.branch 1
                          (.leaf ((some (.add 814 823))))
                          (.leaf ((some (.integer 28))))))))))
              (.branch 20
                (.branch 10
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 573 826))))
                        (.leaf ((some (.mul 227 827)))))
                      (.branch 1
                        (.leaf ((some (.mul 230 4))))
                        (.branch 1
                          (.leaf ((some (.neg 829))))
                          (.leaf ((some (.add 828 830)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 227 4))))
                        (.leaf ((some (.mul 230 827)))))
                      (.branch 1
                        (.leaf ((some (.add 832 833))))
                        (.branch 1
                          (.leaf ((some (.add 824 831))))
                          (.leaf ((some (.add 825 834))))))))
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.integer 36))))
                        (.leaf ((some (.mul 586 837)))))
                      (.branch 1
                        (.leaf ((some (.mul 283 838))))
                        (.branch 1
                          (.leaf ((some (.mul 286 4))))
                          (.leaf ((some (.neg 840)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 839 841))))
                        (.leaf ((some (.mul 283 4)))))
                      (.branch 1
                        (.leaf ((some (.mul 286 838))))
                        (.branch 1
                          (.leaf ((some (.add 843 844))))
                          (.leaf ((some (.add 835 842)))))))))
                (.branch 10
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 836 845))))
                        (.leaf ((some (.integer 45)))))
                      (.branch 1
                        (.leaf ((some (.mul 599 848))))
                        (.branch 1
                          (.leaf ((some (.mul 346 849))))
                          (.leaf ((some (.mul 349 4)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.neg 851))))
                        (.leaf ((some (.add 850 852)))))
                      (.branch 1
                        (.leaf ((some (.mul 346 4))))
                        (.branch 1
                          (.leaf ((some (.mul 349 849))))
                          (.leaf ((some (.add 854 855))))))))
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 846 853))))
                        (.leaf ((some (.add 847 856)))))
                      (.branch 1
                        (.leaf ((some (.integer 55))))
                        (.branch 1
                          (.leaf ((some (.mul 612 859))))
                          (.leaf ((some (.mul 416 860)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 419 4))))
                        (.leaf ((some (.neg 862)))))
                      (.branch 1
                        (.leaf ((some (.add 861 863))))
                        (.branch 1
                          (.leaf ((some (.mul 416 4))))
                          (.leaf ((some (.mul 419 860)))))))))))
            (.branch 39
              (.branch 19
                (.branch 9
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 865 866))))
                        (.leaf ((some (.add 857 864)))))
                      (.branch 1
                        (.leaf ((some (.add 858 867))))
                        (.leaf ((some (.integer 66))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 625 870))))
                        (.leaf ((some (.mul 493 871)))))
                      (.branch 1
                        (.leaf ((some (.mul 496 4))))
                        (.branch 1
                          (.leaf ((some (.neg 873))))
                          (.leaf ((some (.add 872 874))))))))
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 493 4))))
                        (.leaf ((some (.mul 496 871)))))
                      (.branch 1
                        (.leaf ((some (.add 876 877))))
                        (.branch 1
                          (.leaf ((some (.add 868 875))))
                          (.leaf ((some (.add 869 878)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.input 5))))
                        (.leaf ((some (.add 879 881)))))
                      (.branch 1
                        (.leaf ((some (.input 6))))
                        (.branch 1
                          (.leaf ((some (.add 880 883))))
                          (.leaf ((some (.mul 4 3)))))))))
                (.branch 10
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 3 885))))
                        (.leaf ((some (.add 886 639)))))
                      (.branch 1
                        (.leaf ((some (.mul 4 885))))
                        (.branch 1
                          (.leaf ((some (.add 641 888))))
                          (.leaf ((some (.add 4 887)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 4 889))))
                        (.leaf ((some (.mul 14 3)))))
                      (.branch 1
                        (.leaf ((some (.mul 45 892))))
                        (.branch 1
                          (.leaf ((some (.add 893 649))))
                          (.leaf ((some (.mul 48 892))))))))
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 651 895))))
                        (.leaf ((some (.add 890 894)))))
                      (.branch 1
                        (.leaf ((some (.add 891 896))))
                        (.branch 1
                          (.leaf ((some (.mul 514 3))))
                          (.leaf ((some (.mul 59 899)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 900 659))))
                        (.leaf ((some (.mul 62 899)))))
                      (.branch 1
                        (.leaf ((some (.add 661 902))))
                        (.branch 1
                          (.leaf ((some (.add 897 901))))
                          (.leaf ((some (.add 898 903))))))))))
              (.branch 20
                (.branch 10
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 527 3))))
                        (.leaf ((some (.mul 80 906)))))
                      (.branch 1
                        (.leaf ((some (.add 907 669))))
                        (.branch 1
                          (.leaf ((some (.mul 83 906))))
                          (.leaf ((some (.add 671 909)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 904 908))))
                        (.leaf ((some (.add 905 910)))))
                      (.branch 1
                        (.leaf ((some (.mul 539 3))))
                        (.branch 1
                          (.leaf ((some (.mul 108 913))))
                          (.leaf ((some (.add 914 679))))))))
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 111 913))))
                        (.leaf ((some (.add 681 916)))))
                      (.branch 1
                        (.leaf ((some (.add 911 915))))
                        (.branch 1
                          (.leaf ((some (.add 912 917))))
                          (.leaf ((some (.mul 552 3)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 143 920))))
                        (.leaf ((some (.add 921 689)))))
                      (.branch 1
                        (.leaf ((some (.mul 146 920))))
                        (.branch 1
                          (.leaf ((some (.add 691 923))))
                          (.leaf ((some (.add 918 922)))))))))
                (.branch 10
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 919 924))))
                        (.leaf ((some (.mul 565 3)))))
                      (.branch 1
                        (.leaf ((some (.mul 185 927))))
                        (.branch 1
                          (.leaf ((some (.add 928 699))))
                          (.leaf ((some (.mul 188 927)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 701 930))))
                        (.leaf ((some (.add 925 929)))))
                      (.branch 1
                        (.leaf ((some (.add 926 931))))
                        (.branch 1
                          (.leaf ((some (.mul 578 3))))
                          (.leaf ((some (.mul 234 934))))))))
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 935 709))))
                        (.leaf ((some (.mul 237 934)))))
                      (.branch 1
                        (.leaf ((some (.add 711 937))))
                        (.branch 1
                          (.leaf ((some (.add 932 936))))
                          (.leaf ((some (.add 933 938)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 591 3))))
                        (.leaf ((some (.mul 290 941)))))
                      (.branch 1
                        (.leaf ((some (.add 942 719))))
                        (.branch 1
                          (.leaf ((some (.mul 293 941))))
                          (.leaf ((some (.add 721 944)))))))))))))
        (.branch 158
          (.branch 79
            (.branch 39
              (.branch 19
                (.branch 9
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 939 943))))
                        (.leaf ((some (.add 940 945)))))
                      (.branch 1
                        (.leaf ((some (.mul 604 3))))
                        (.leaf ((some (.mul 353 948))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 949 729))))
                        (.leaf ((some (.mul 356 948)))))
                      (.branch 1
                        (.leaf ((some (.add 731 951))))
                        (.branch 1
                          (.leaf ((some (.add 946 950))))
                          (.leaf ((some (.add 947 952))))))))
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 617 3))))
                        (.leaf ((some (.mul 423 955)))))
                      (.branch 1
                        (.leaf ((some (.add 956 739))))
                        (.branch 1
                          (.leaf ((some (.mul 426 955))))
                          (.leaf ((some (.add 741 958)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 953 957))))
                        (.leaf ((some (.add 954 959)))))
                      (.branch 1
                        (.leaf ((some (.mul 630 3))))
                        (.branch 1
                          (.leaf ((some (.mul 500 962))))
                          (.leaf ((some (.add 963 749)))))))))
                (.branch 10
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 503 962))))
                        (.leaf ((some (.add 751 965)))))
                      (.branch 1
                        (.leaf ((some (.add 960 964))))
                        (.branch 1
                          (.leaf ((some (.add 961 966))))
                          (.leaf ((some (.input 7)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 967 969))))
                        (.leaf ((some (.input 8)))))
                      (.branch 1
                        (.leaf ((some (.add 968 971))))
                        (.branch 1
                          (.leaf ((some (.mul 505 4))))
                          (.leaf ((some (.mul 3 973))))))))
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 974 639))))
                        (.leaf ((some (.mul 4 973)))))
                      (.branch 1
                        (.leaf ((some (.add 641 976))))
                        (.branch 1
                          (.leaf ((some (.add 764 975))))
                          (.leaf ((some (.add 765 977)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 509 782))))
                        (.leaf ((some (.mul 45 980)))))
                      (.branch 1
                        (.leaf ((some (.add 981 649))))
                        (.branch 1
                          (.leaf ((some (.mul 48 980))))
                          (.leaf ((some (.add 651 983))))))))))
              (.branch 20
                (.branch 10
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 978 982))))
                        (.leaf ((some (.add 979 984)))))
                      (.branch 1
                        (.leaf ((some (.integer 30))))
                        (.branch 1
                          (.leaf ((some (.mul 522 987))))
                          (.leaf ((some (.mul 66 988)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 69 4))))
                        (.leaf ((some (.neg 990)))))
                      (.branch 1
                        (.leaf ((some (.add 989 991))))
                        (.branch 1
                          (.leaf ((some (.mul 66 4))))
                          (.leaf ((some (.mul 69 988))))))))
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 993 994))))
                        (.leaf ((some (.add 985 992)))))
                      (.branch 1
                        (.leaf ((some (.add 986 995))))
                        (.branch 1
                          (.leaf ((some (.integer 90))))
                          (.leaf ((some (.mul 534 998)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 94 999))))
                        (.leaf ((some (.mul 97 4)))))
                      (.branch 1
                        (.leaf ((some (.neg 1001))))
                        (.branch 1
                          (.leaf ((some (.add 1000 1002))))
                          (.leaf ((some (.mul 94 4)))))))))
                (.branch 10
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 97 999))))
                        (.leaf ((some (.add 1004 1005)))))
                      (.branch 1
                        (.leaf ((some (.add 996 1003))))
                        (.branch 1
                          (.leaf ((some (.add 997 1006))))
                          (.leaf ((some (.integer 210)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 547 1009))))
                        (.leaf ((some (.mul 129 1010)))))
                      (.branch 1
                        (.leaf ((some (.mul 132 4))))
                        (.branch 1
                          (.leaf ((some (.neg 1012))))
                          (.leaf ((some (.add 1011 1013))))))))
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 129 4))))
                        (.leaf ((some (.mul 132 1010)))))
                      (.branch 1
                        (.leaf ((some (.add 1015 1016))))
                        (.branch 1
                          (.leaf ((some (.add 1007 1014))))
                          (.leaf ((some (.add 1008 1017)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.integer 420))))
                        (.leaf ((some (.mul 560 1020)))))
                      (.branch 1
                        (.leaf ((some (.mul 171 1021))))
                        (.branch 1
                          (.leaf ((some (.mul 174 4))))
                          (.leaf ((some (.neg 1023)))))))))))
            (.branch 39
              (.branch 19
                (.branch 9
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1022 1024))))
                        (.leaf ((some (.mul 171 4)))))
                      (.branch 1
                        (.leaf ((some (.mul 174 1021))))
                        (.leaf ((some (.add 1026 1027))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1018 1025))))
                        (.leaf ((some (.add 1019 1028)))))
                      (.branch 1
                        (.leaf ((some (.integer 756))))
                        (.branch 1
                          (.leaf ((some (.mul 573 1031))))
                          (.leaf ((some (.mul 220 1032))))))))
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 223 4))))
                        (.leaf ((some (.neg 1034)))))
                      (.branch 1
                        (.leaf ((some (.add 1033 1035))))
                        (.branch 1
                          (.leaf ((some (.mul 220 4))))
                          (.leaf ((some (.mul 223 1032)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1037 1038))))
                        (.leaf ((some (.add 1029 1036)))))
                      (.branch 1
                        (.leaf ((some (.add 1030 1039))))
                        (.branch 1
                          (.leaf ((some (.integer 1260))))
                          (.leaf ((some (.mul 586 1042)))))))))
                (.branch 10
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 276 1043))))
                        (.leaf ((some (.mul 279 4)))))
                      (.branch 1
                        (.leaf ((some (.neg 1045))))
                        (.branch 1
                          (.leaf ((some (.add 1044 1046))))
                          (.leaf ((some (.mul 276 4)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 279 1043))))
                        (.leaf ((some (.add 1048 1049)))))
                      (.branch 1
                        (.leaf ((some (.add 1040 1047))))
                        (.branch 1
                          (.leaf ((some (.add 1041 1050))))
                          (.leaf ((some (.integer 1980))))))))
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 599 1053))))
                        (.leaf ((some (.mul 339 1054)))))
                      (.branch 1
                        (.leaf ((some (.mul 342 4))))
                        (.branch 1
                          (.leaf ((some (.neg 1056))))
                          (.leaf ((some (.add 1055 1057)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 339 4))))
                        (.leaf ((some (.mul 342 1054)))))
                      (.branch 1
                        (.leaf ((some (.add 1059 1060))))
                        (.branch 1
                          (.leaf ((some (.add 1051 1058))))
                          (.leaf ((some (.add 1052 1061))))))))))
              (.branch 20
                (.branch 10
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.integer 2970))))
                        (.leaf ((some (.mul 612 1064)))))
                      (.branch 1
                        (.leaf ((some (.mul 409 1065))))
                        (.branch 1
                          (.leaf ((some (.mul 412 4))))
                          (.leaf ((some (.neg 1067)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1066 1068))))
                        (.leaf ((some (.mul 409 4)))))
                      (.branch 1
                        (.leaf ((some (.mul 412 1065))))
                        (.branch 1
                          (.leaf ((some (.add 1070 1071))))
                          (.leaf ((some (.add 1062 1069))))))))
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1063 1072))))
                        (.leaf ((some (.integer 4290)))))
                      (.branch 1
                        (.leaf ((some (.mul 625 1075))))
                        (.branch 1
                          (.leaf ((some (.mul 486 1076))))
                          (.leaf ((some (.mul 489 4)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.neg 1078))))
                        (.leaf ((some (.add 1077 1079)))))
                      (.branch 1
                        (.leaf ((some (.mul 486 4))))
                        (.branch 1
                          (.leaf ((some (.mul 489 1076))))
                          (.leaf ((some (.add 1081 1082)))))))))
                (.branch 10
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1073 1080))))
                        (.leaf ((some (.add 1074 1083)))))
                      (.branch 1
                        (.leaf ((some (.input 9))))
                        (.branch 1
                          (.leaf ((some (.add 1084 1086))))
                          (.leaf ((some (.input 10)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1085 1088))))
                        (.leaf ((some (.mul 3 638)))))
                      (.branch 1
                        (.leaf ((some (.add 1090 639))))
                        (.branch 1
                          (.leaf ((some (.mul 4 638))))
                          (.leaf ((some (.add 641 1092))))))))
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 4 1091))))
                        (.leaf ((some (.add 4 1093)))))
                      (.branch 1
                        (.leaf ((some (.mul 3 892))))
                        (.branch 1
                          (.leaf ((some (.add 1096 639))))
                          (.leaf ((some (.mul 4 892)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 641 1098))))
                        (.leaf ((some (.add 1094 1097)))))
                      (.branch 1
                        (.leaf ((some (.add 1095 1099))))
                        (.branch 1
                          (.leaf ((some (.mul 514 23))))
                          (.leaf ((some (.mul 52 1102))))))))))))
          (.branch 79
            (.branch 39
              (.branch 19
                (.branch 9
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1103 775))))
                        (.leaf ((some (.mul 55 1102)))))
                      (.branch 1
                        (.leaf ((some (.add 777 1105))))
                        (.leaf ((some (.add 1100 1104))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1101 1106))))
                        (.leaf ((some (.mul 527 782)))))
                      (.branch 1
                        (.leaf ((some (.mul 73 1109))))
                        (.branch 1
                          (.leaf ((some (.add 1110 786))))
                          (.leaf ((some (.mul 76 1109))))))))
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 788 1112))))
                        (.leaf ((some (.add 1107 1111)))))
                      (.branch 1
                        (.leaf ((some (.add 1108 1113))))
                        (.branch 1
                          (.leaf ((some (.mul 539 793))))
                          (.leaf ((some (.mul 101 1116)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1117 797))))
                        (.leaf ((some (.mul 104 1116)))))
                      (.branch 1
                        (.leaf ((some (.add 799 1119))))
                        (.branch 1
                          (.leaf ((some (.add 1114 1118))))
                          (.leaf ((some (.add 1115 1120)))))))))
                (.branch 10
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 552 804))))
                        (.leaf ((some (.mul 136 1123)))))
                      (.branch 1
                        (.leaf ((some (.add 1124 808))))
                        (.branch 1
                          (.leaf ((some (.mul 139 1123))))
                          (.leaf ((some (.add 810 1126)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1121 1125))))
                        (.leaf ((some (.add 1122 1127)))))
                      (.branch 1
                        (.leaf ((some (.mul 565 815))))
                        (.branch 1
                          (.leaf ((some (.mul 178 1130))))
                          (.leaf ((some (.add 1131 819))))))))
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 181 1130))))
                        (.leaf ((some (.add 821 1133)))))
                      (.branch 1
                        (.leaf ((some (.add 1128 1132))))
                        (.branch 1
                          (.leaf ((some (.add 1129 1134))))
                          (.leaf ((some (.mul 578 826)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 227 1137))))
                        (.leaf ((some (.add 1138 830)))))
                      (.branch 1
                        (.leaf ((some (.mul 230 1137))))
                        (.branch 1
                          (.leaf ((some (.add 832 1140))))
                          (.leaf ((some (.add 1135 1139))))))))))
              (.branch 20
                (.branch 10
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1136 1141))))
                        (.leaf ((some (.mul 591 837)))))
                      (.branch 1
                        (.leaf ((some (.mul 283 1144))))
                        (.branch 1
                          (.leaf ((some (.add 1145 841))))
                          (.leaf ((some (.mul 286 1144)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 843 1147))))
                        (.leaf ((some (.add 1142 1146)))))
                      (.branch 1
                        (.leaf ((some (.add 1143 1148))))
                        (.branch 1
                          (.leaf ((some (.mul 604 848))))
                          (.leaf ((some (.mul 346 1151))))))))
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1152 852))))
                        (.leaf ((some (.mul 349 1151)))))
                      (.branch 1
                        (.leaf ((some (.add 854 1154))))
                        (.branch 1
                          (.leaf ((some (.add 1149 1153))))
                          (.leaf ((some (.add 1150 1155)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 617 859))))
                        (.leaf ((some (.mul 416 1158)))))
                      (.branch 1
                        (.leaf ((some (.add 1159 863))))
                        (.branch 1
                          (.leaf ((some (.mul 419 1158))))
                          (.leaf ((some (.add 865 1161)))))))))
                (.branch 10
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1156 1160))))
                        (.leaf ((some (.add 1157 1162)))))
                      (.branch 1
                        (.leaf ((some (.mul 630 870))))
                        (.branch 1
                          (.leaf ((some (.mul 493 1165))))
                          (.leaf ((some (.add 1166 874)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 496 1165))))
                        (.leaf ((some (.add 876 1168)))))
                      (.branch 1
                        (.leaf ((some (.add 1163 1167))))
                        (.branch 1
                          (.leaf ((some (.add 1164 1169))))
                          (.leaf ((some (.input 11))))))))
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1170 1172))))
                        (.leaf ((some (.input 12)))))
                      (.branch 1
                        (.leaf ((some (.add 1171 1174))))
                        (.branch 1
                          (.leaf ((some (.mul 45 885))))
                          (.leaf ((some (.add 1176 649)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 48 885))))
                        (.leaf ((some (.add 651 1178)))))
                      (.branch 1
                        (.leaf ((some (.add 890 1177))))
                        (.branch 1
                          (.leaf ((some (.add 891 1179))))
                          (.leaf ((some (.mul 519 3)))))))))))
            (.branch 39
              (.branch 19
                (.branch 9
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 59 1182))))
                        (.leaf ((some (.add 1183 659)))))
                      (.branch 1
                        (.leaf ((some (.mul 62 1182))))
                        (.leaf ((some (.add 661 1185))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1180 1184))))
                        (.leaf ((some (.add 1181 1186)))))
                      (.branch 1
                        (.leaf ((some (.mul 531 3))))
                        (.branch 1
                          (.leaf ((some (.mul 80 1189))))
                          (.leaf ((some (.add 1190 669))))))))
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 83 1189))))
                        (.leaf ((some (.add 671 1192)))))
                      (.branch 1
                        (.leaf ((some (.add 1187 1191))))
                        (.branch 1
                          (.leaf ((some (.add 1188 1193))))
                          (.leaf ((some (.mul 544 3)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 108 1196))))
                        (.leaf ((some (.add 1197 679)))))
                      (.branch 1
                        (.leaf ((some (.mul 111 1196))))
                        (.branch 1
                          (.leaf ((some (.add 681 1199))))
                          (.leaf ((some (.add 1194 1198)))))))))
                (.branch 10
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1195 1200))))
                        (.leaf ((some (.mul 557 3)))))
                      (.branch 1
                        (.leaf ((some (.mul 143 1203))))
                        (.branch 1
                          (.leaf ((some (.add 1204 689))))
                          (.leaf ((some (.mul 146 1203)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 691 1206))))
                        (.leaf ((some (.add 1201 1205)))))
                      (.branch 1
                        (.leaf ((some (.add 1202 1207))))
                        (.branch 1
                          (.leaf ((some (.mul 570 3))))
                          (.leaf ((some (.mul 185 1210))))))))
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1211 699))))
                        (.leaf ((some (.mul 188 1210)))))
                      (.branch 1
                        (.leaf ((some (.add 701 1213))))
                        (.branch 1
                          (.leaf ((some (.add 1208 1212))))
                          (.leaf ((some (.add 1209 1214)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 583 3))))
                        (.leaf ((some (.mul 234 1217)))))
                      (.branch 1
                        (.leaf ((some (.add 1218 709))))
                        (.branch 1
                          (.leaf ((some (.mul 237 1217))))
                          (.leaf ((some (.add 711 1220))))))))))
              (.branch 20
                (.branch 10
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1215 1219))))
                        (.leaf ((some (.add 1216 1221)))))
                      (.branch 1
                        (.leaf ((some (.mul 596 3))))
                        (.branch 1
                          (.leaf ((some (.mul 290 1224))))
                          (.leaf ((some (.add 1225 719)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 293 1224))))
                        (.leaf ((some (.add 721 1227)))))
                      (.branch 1
                        (.leaf ((some (.add 1222 1226))))
                        (.branch 1
                          (.leaf ((some (.add 1223 1228))))
                          (.leaf ((some (.mul 609 3))))))))
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 353 1231))))
                        (.leaf ((some (.add 1232 729)))))
                      (.branch 1
                        (.leaf ((some (.mul 356 1231))))
                        (.branch 1
                          (.leaf ((some (.add 731 1234))))
                          (.leaf ((some (.add 1229 1233)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1230 1235))))
                        (.leaf ((some (.mul 622 3)))))
                      (.branch 1
                        (.leaf ((some (.mul 423 1238))))
                        (.branch 1
                          (.leaf ((some (.add 1239 739))))
                          (.leaf ((some (.mul 426 1238)))))))))
                (.branch 10
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 741 1241))))
                        (.leaf ((some (.add 1236 1240)))))
                      (.branch 1
                        (.leaf ((some (.add 1237 1242))))
                        (.branch 1
                          (.leaf ((some (.mul 635 3))))
                          (.leaf ((some (.mul 500 1245)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1246 749))))
                        (.leaf ((some (.mul 503 1245)))))
                      (.branch 1
                        (.leaf ((some (.add 751 1248))))
                        (.branch 1
                          (.leaf ((some (.add 1243 1247))))
                          (.leaf ((some (.add 1244 1249))))))))
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.input 13))))
                        (.leaf ((some (.add 1250 1252)))))
                      (.branch 1
                        (.leaf ((some (.input 14))))
                        (.branch 1
                          (.leaf ((some (.add 1251 1254))))
                          (.leaf ((some (.mul 882 10)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 884 13))))
                        (.leaf ((some (.neg 1257)))))
                      (.branch 1
                        (.leaf ((some (.add 1256 1258))))
                        (.branch 1
                          (.leaf ((some (.mul 882 13))))
                          (.leaf ((some (.mul 884 10)))))))))))))))
    (.branch 631
      (.branch 315
        (.branch 157
          (.branch 78
            (.branch 39
              (.branch 19
                (.branch 9
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1260 1261))))
                        (.leaf ((some (.mul 882 18)))))
                      (.branch 1
                        (.leaf ((some (.mul 884 22))))
                        (.leaf ((some (.neg 1264))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1263 1265))))
                        (.leaf ((some (.mul 882 22)))))
                      (.branch 1
                        (.leaf ((some (.mul 884 18))))
                        (.branch 1
                          (.leaf ((some (.add 1267 1268))))
                          (.leaf ((some (.mul 1266 0))))))))
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 1269 4))))
                        (.leaf ((some (.neg 1271)))))
                      (.branch 1
                        (.leaf ((some (.add 1270 1272))))
                        (.branch 1
                          (.leaf ((some (.mul 1266 4))))
                          (.leaf ((some (.mul 1269 0)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1274 1275))))
                        (.leaf ((some (.mul 1087 10)))))
                      (.branch 1
                        (.leaf ((some (.mul 1089 13))))
                        (.branch 1
                          (.leaf ((some (.neg 1278))))
                          (.leaf ((some (.add 1277 1279)))))))))
                (.branch 10
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 1087 13))))
                        (.leaf ((some (.mul 1089 10)))))
                      (.branch 1
                        (.leaf ((some (.add 1281 1282))))
                        (.branch 1
                          (.leaf ((some (.mul 1280 10))))
                          (.leaf ((some (.mul 1283 13)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.neg 1285))))
                        (.leaf ((some (.add 1284 1286)))))
                      (.branch 1
                        (.leaf ((some (.mul 1280 13))))
                        (.branch 1
                          (.leaf ((some (.mul 1283 10))))
                          (.leaf ((some (.add 1288 1289))))))))
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 1280 18))))
                        (.leaf ((some (.mul 1283 22)))))
                      (.branch 1
                        (.leaf ((some (.neg 1292))))
                        (.branch 1
                          (.leaf ((some (.add 1291 1293))))
                          (.leaf ((some (.mul 1280 22)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 1283 18))))
                        (.leaf ((some (.add 1295 1296)))))
                      (.branch 1
                        (.leaf ((some (.mul 1294 0))))
                        (.branch 1
                          (.leaf ((some (.mul 1297 4))))
                          (.leaf ((some (.neg 1299))))))))))
              (.branch 19
                (.branch 9
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1298 1300))))
                        (.leaf ((some (.mul 1294 4)))))
                      (.branch 1
                        (.leaf ((some (.mul 1297 0))))
                        (.leaf ((some (.add 1302 1303))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1301 1266))))
                        (.leaf ((some (.add 1304 1269)))))
                      (.branch 1
                        (.leaf ((some (.mul 1087 18))))
                        (.branch 1
                          (.leaf ((some (.mul 1089 22))))
                          (.leaf ((some (.neg 1308))))))))
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1307 1309))))
                        (.leaf ((some (.mul 1087 22)))))
                      (.branch 1
                        (.leaf ((some (.mul 1089 18))))
                        (.branch 1
                          (.leaf ((some (.add 1311 1312))))
                          (.leaf ((some (.mul 1310 18)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 1313 22))))
                        (.leaf ((some (.neg 1315)))))
                      (.branch 1
                        (.leaf ((some (.add 1314 1316))))
                        (.branch 1
                          (.leaf ((some (.mul 1310 22))))
                          (.leaf ((some (.mul 1313 18)))))))))
                (.branch 10
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1318 1319))))
                        (.leaf ((some (.pow 0 2)))))
                      (.branch 1
                        (.leaf ((some (.mul 1317 1321))))
                        (.branch 1
                          (.leaf ((some (.mul 1320 4))))
                          (.leaf ((some (.neg 1323)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1322 1324))))
                        (.leaf ((some (.mul 1317 4)))))
                      (.branch 1
                        (.leaf ((some (.mul 1320 1321))))
                        (.branch 1
                          (.leaf ((some (.add 1326 1327))))
                          (.leaf ((some (.mul 882 30))))))))
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 884 34))))
                        (.leaf ((some (.neg 1330)))))
                      (.branch 1
                        (.leaf ((some (.add 1329 1331))))
                        (.branch 1
                          (.leaf ((some (.mul 882 34))))
                          (.leaf ((some (.mul 884 30)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1333 1334))))
                        (.leaf ((some (.mul 1332 0)))))
                      (.branch 1
                        (.leaf ((some (.mul 1335 4))))
                        (.branch 1
                          (.leaf ((some (.neg 1337))))
                          (.leaf ((some (.add 1336 1338)))))))))))
            (.branch 39
              (.branch 19
                (.branch 9
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 1332 4))))
                        (.leaf ((some (.mul 1335 0)))))
                      (.branch 1
                        (.leaf ((some (.add 1340 1341))))
                        (.leaf ((some (.add 1325 1339))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1328 1342))))
                        (.leaf ((some (.mul 1173 10)))))
                      (.branch 1
                        (.leaf ((some (.mul 1175 13))))
                        (.branch 1
                          (.leaf ((some (.neg 1346))))
                          (.leaf ((some (.add 1345 1347))))))))
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 1173 13))))
                        (.leaf ((some (.mul 1175 10)))))
                      (.branch 1
                        (.leaf ((some (.add 1349 1350))))
                        (.branch 1
                          (.leaf ((some (.mul 1173 18))))
                          (.leaf ((some (.mul 1175 22)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.neg 1353))))
                        (.leaf ((some (.add 1352 1354)))))
                      (.branch 1
                        (.leaf ((some (.mul 1173 22))))
                        (.branch 1
                          (.leaf ((some (.mul 1175 18))))
                          (.leaf ((some (.add 1356 1357)))))))))
                (.branch 10
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 1355 0))))
                        (.leaf ((some (.mul 1358 4)))))
                      (.branch 1
                        (.leaf ((some (.neg 1360))))
                        (.branch 1
                          (.leaf ((some (.add 1359 1361))))
                          (.leaf ((some (.mul 1355 4)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 1358 0))))
                        (.leaf ((some (.add 1363 1364)))))
                      (.branch 1
                        (.leaf ((some (.pow 757 2))))
                        (.branch 1
                          (.leaf ((some (.pow 759 2))))
                          (.leaf ((some (.add 1366 1367))))))))
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 504 1368))))
                        (.leaf ((some (.mul 3 515)))))
                      (.branch 1
                        (.leaf ((some (.neg 759))))
                        (.branch 1
                          (.leaf ((some (.mul 1259 757))))
                          (.leaf ((some (.mul 1262 1371)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.neg 1373))))
                        (.leaf ((some (.add 1372 1374)))))
                      (.branch 1
                        (.leaf ((some (.mul 1259 1371))))
                        (.branch 1
                          (.leaf ((some (.mul 1262 757))))
                          (.leaf ((some (.add 1376 1377))))))))))
              (.branch 20
                (.branch 10
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 1370 1375))))
                        (.leaf ((some (.mul 1273 757)))))
                      (.branch 1
                        (.leaf ((some (.mul 1276 1371))))
                        (.branch 1
                          (.leaf ((some (.neg 1381))))
                          (.leaf ((some (.add 1380 1382)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 1273 1371))))
                        (.leaf ((some (.mul 1276 757)))))
                      (.branch 1
                        (.leaf ((some (.add 1384 1385))))
                        (.branch 1
                          (.leaf ((some (.mul 1370 1383))))
                          (.leaf ((some (.mul 1368 14))))))))
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 970 757))))
                        (.leaf ((some (.mul 972 1371)))))
                      (.branch 1
                        (.leaf ((some (.neg 1390))))
                        (.branch 1
                          (.leaf ((some (.add 1389 1391))))
                          (.leaf ((some (.mul 970 1371)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 972 757))))
                        (.leaf ((some (.add 1393 1394)))))
                      (.branch 1
                        (.leaf ((some (.mul 1370 1392))))
                        (.branch 1
                          (.leaf ((some (.add 1388 1396))))
                          (.leaf ((some (.mul 1287 757)))))))))
                (.branch 10
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 1290 1371))))
                        (.leaf ((some (.neg 1399)))))
                      (.branch 1
                        (.leaf ((some (.add 1398 1400))))
                        (.branch 1
                          (.leaf ((some (.mul 1287 1371))))
                          (.leaf ((some (.mul 1290 757)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1402 1403))))
                        (.leaf ((some (.pow 1259 2)))))
                      (.branch 1
                        (.leaf ((some (.pow 1262 2))))
                        (.branch 1
                          (.leaf ((some (.add 1405 1406))))
                          (.leaf ((some (.add 1401 1407))))))))
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 1370 1408))))
                        (.leaf ((some (.mul 1305 757)))))
                      (.branch 1
                        (.leaf ((some (.mul 1306 1371))))
                        (.branch 1
                          (.leaf ((some (.neg 1411))))
                          (.leaf ((some (.add 1410 1412)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 1305 1371))))
                        (.leaf ((some (.mul 1306 757)))))
                      (.branch 1
                        (.leaf ((some (.add 1414 1415))))
                        (.branch 1
                          (.leaf ((some (.neg 1276))))
                          (.leaf ((some (.mul 1259 1273))))))))))))
          (.branch 79
            (.branch 39
              (.branch 19
                (.branch 9
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 1262 1417))))
                        (.leaf ((some (.neg 1419)))))
                      (.branch 1
                        (.leaf ((some (.add 1418 1420))))
                        (.leaf ((some (.mul 1259 1417))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 1262 1273))))
                        (.leaf ((some (.add 1422 1423)))))
                      (.branch 1
                        (.leaf ((some (.add 1413 1421))))
                        (.branch 1
                          (.leaf ((some (.add 1416 1424))))
                          (.leaf ((some (.mul 1370 1425))))))))
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 1343 757))))
                        (.leaf ((some (.mul 1344 1371)))))
                      (.branch 1
                        (.leaf ((some (.neg 1429))))
                        (.branch 1
                          (.leaf ((some (.add 1428 1430))))
                          (.leaf ((some (.mul 1343 1371)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 1344 757))))
                        (.leaf ((some (.add 1432 1433)))))
                      (.branch 1
                        (.leaf ((some (.pow 1273 2))))
                        (.branch 1
                          (.leaf ((some (.pow 1276 2))))
                          (.leaf ((some (.add 1435 1436)))))))))
                (.branch 10
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1431 1437))))
                        (.leaf ((some (.mul 1370 1438)))))
                      (.branch 1
                        (.leaf ((some (.mul 1375 515))))
                        (.branch 1
                          (.leaf ((some (.mul 1348 757))))
                          (.leaf ((some (.mul 1351 1371)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.neg 1442))))
                        (.leaf ((some (.add 1441 1443)))))
                      (.branch 1
                        (.leaf ((some (.mul 1348 1371))))
                        (.branch 1
                          (.leaf ((some (.mul 1351 757))))
                          (.leaf ((some (.add 1445 1446))))))))
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.neg 972))))
                        (.leaf ((some (.mul 1259 970)))))
                      (.branch 1
                        (.leaf ((some (.mul 1262 1448))))
                        (.branch 1
                          (.leaf ((some (.neg 1450))))
                          (.leaf ((some (.add 1449 1451)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 1259 1448))))
                        (.leaf ((some (.mul 1262 970)))))
                      (.branch 1
                        (.leaf ((some (.add 1453 1454))))
                        (.branch 1
                          (.leaf ((some (.add 1444 1452))))
                          (.leaf ((some (.add 1447 1455))))))))))
              (.branch 20
                (.branch 10
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 1370 1456))))
                        (.leaf ((some (.add 1440 1458)))))
                      (.branch 1
                        (.leaf ((some (.mul 1383 515))))
                        (.branch 1
                          (.leaf ((some (.mul 1362 757))))
                          (.leaf ((some (.mul 1365 1371)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.neg 1462))))
                        (.leaf ((some (.add 1461 1463)))))
                      (.branch 1
                        (.leaf ((some (.mul 1362 1371))))
                        (.branch 1
                          (.leaf ((some (.mul 1365 757))))
                          (.leaf ((some (.add 1465 1466))))))))
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 1273 970))))
                        (.leaf ((some (.mul 1276 1448)))))
                      (.branch 1
                        (.leaf ((some (.neg 1469))))
                        (.branch 1
                          (.leaf ((some (.add 1468 1470))))
                          (.leaf ((some (.mul 1273 1448)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 1276 970))))
                        (.leaf ((some (.add 1472 1473)))))
                      (.branch 1
                        (.leaf ((some (.add 1464 1471))))
                        (.branch 1
                          (.leaf ((some (.add 1467 1474))))
                          (.leaf ((some (.mul 1370 1475)))))))))
                (.branch 10
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1460 1477))))
                        (.leaf ((some (.integer 16)))))
                      (.branch 1
                        (.leaf ((some (.mul 1392 1479))))
                        (.branch 1
                          (.leaf ((some (.mul 1253 757))))
                          (.leaf ((some (.mul 1255 1371)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.neg 1482))))
                        (.leaf ((some (.add 1481 1483)))))
                      (.branch 1
                        (.leaf ((some (.mul 1253 1371))))
                        (.branch 1
                          (.leaf ((some (.mul 1255 757))))
                          (.leaf ((some (.add 1485 1486))))))))
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.pow 970 2))))
                        (.leaf ((some (.pow 972 2)))))
                      (.branch 1
                        (.leaf ((some (.add 1488 1489))))
                        (.branch 1
                          (.leaf ((some (.add 1484 1490))))
                          (.leaf ((some (.mul 1370 1491)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1480 1492))))
                        (.leaf ((some (.mul 2 14)))))
                      (.branch 1
                        (.leaf ((some (.add 1494 31))))
                        (.branch 1
                          (.leaf ((some (.add 1494 506))))
                          (.leaf ((some (.mul 1496 1495)))))))))))
            (.branch 39
              (.branch 19
                (.branch 9
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1497 7))))
                        (.leaf ((some (.mul 1495 14)))))
                      (.branch 1
                        (.leaf ((some (.mul 1496 14))))
                        (.leaf ((some (.add 1499 1500))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1501 513))))
                        (.leaf ((some (.mul 1496 4)))))
                      (.branch 1
                        (.leaf ((some (.add 516 1503))))
                        (.branch 1
                          (.leaf ((some (.add 1504 513))))
                          (.leaf ((some (.mul 1496 1498))))))))
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.neg 1495))))
                        (.leaf ((some (.add 1506 1507)))))
                      (.branch 1
                        (.leaf ((some (.mul 1498 14))))
                        (.branch 1
                          (.leaf ((some (.mul 1496 1502))))
                          (.leaf ((some (.add 1509 1510)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1511 526))))
                        (.leaf ((some (.mul 1502 515)))))
                      (.branch 1
                        (.leaf ((some (.mul 1496 1505))))
                        (.branch 1
                          (.leaf ((some (.add 1513 1514))))
                          (.leaf ((some (.add 1515 513)))))))))
                (.branch 10
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 1496 1508))))
                        (.leaf ((some (.neg 1498)))))
                      (.branch 1
                        (.leaf ((some (.add 1517 1518))))
                        (.branch 1
                          (.leaf ((some (.mul 1508 14))))
                          (.leaf ((some (.mul 1496 1512)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1520 1521))))
                        (.leaf ((some (.neg 1502)))))
                      (.branch 1
                        (.leaf ((some (.add 1522 1523))))
                        (.branch 1
                          (.leaf ((some (.mul 1512 515))))
                          (.leaf ((some (.mul 1496 1516))))))))
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1525 1526))))
                        (.leaf ((some (.neg 1505)))))
                      (.branch 1
                        (.leaf ((some (.add 1527 1528))))
                        (.branch 1
                          (.leaf ((some (.mul 1496 1519))))
                          (.leaf ((some (.neg 1508)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1530 1531))))
                        (.leaf ((some (.mul 1519 14)))))
                      (.branch 1
                        (.leaf ((some (.mul 1496 1524))))
                        (.branch 1
                          (.leaf ((some (.add 1533 1534))))
                          (.leaf ((some (.neg 1512))))))))))
              (.branch 20
                (.branch 10
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1535 1536))))
                        (.leaf ((some (.mul 1524 515)))))
                      (.branch 1
                        (.leaf ((some (.mul 1496 1529))))
                        (.branch 1
                          (.leaf ((some (.add 1538 1539))))
                          (.leaf ((some (.neg 1516)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1540 1541))))
                        (.leaf ((some (.mul 1496 1532)))))
                      (.branch 1
                        (.leaf ((some (.neg 1519))))
                        (.branch 1
                          (.leaf ((some (.add 1543 1544))))
                          (.leaf ((some (.mul 1532 14))))))))
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 1496 1537))))
                        (.leaf ((some (.add 1546 1547)))))
                      (.branch 1
                        (.leaf ((some (.neg 1524))))
                        (.branch 1
                          (.leaf ((some (.add 1548 1549))))
                          (.leaf ((some (.mul 1537 515)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 1496 1542))))
                        (.leaf ((some (.add 1551 1552)))))
                      (.branch 1
                        (.leaf ((some (.neg 1529))))
                        (.branch 1
                          (.leaf ((some (.add 1553 1554))))
                          (.leaf ((some (.mul 1496 1545)))))))))
                (.branch 10
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.neg 1532))))
                        (.leaf ((some (.add 1556 1557)))))
                      (.branch 1
                        (.leaf ((some (.mul 1545 14))))
                        (.branch 1
                          (.leaf ((some (.mul 1496 1550))))
                          (.leaf ((some (.add 1559 1560)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.neg 1537))))
                        (.leaf ((some (.add 1561 1562)))))
                      (.branch 1
                        (.leaf ((some (.mul 1550 515))))
                        (.branch 1
                          (.leaf ((some (.mul 1496 1555))))
                          (.leaf ((some (.add 1564 1565))))))))
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.neg 1542))))
                        (.leaf ((some (.add 1566 1567)))))
                      (.branch 1
                        (.leaf ((some (.mul 1496 1558))))
                        (.branch 1
                          (.leaf ((some (.neg 1545))))
                          (.leaf ((some (.add 1569 1570)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 1558 14))))
                        (.leaf ((some (.mul 1496 1563)))))
                      (.branch 1
                        (.leaf ((some (.add 1572 1573))))
                        (.branch 1
                          (.leaf ((some (.neg 1550))))
                          (.leaf ((some (.add 1574 1575)))))))))))))
        (.branch 158
          (.branch 79
            (.branch 39
              (.branch 19
                (.branch 9
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 1563 515))))
                        (.leaf ((some (.mul 1496 1568)))))
                      (.branch 1
                        (.leaf ((some (.add 1577 1578))))
                        (.leaf ((some (.neg 1555))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1579 1580))))
                        (.leaf ((some (.mul 1496 1571)))))
                      (.branch 1
                        (.leaf ((some (.neg 1558))))
                        (.branch 1
                          (.leaf ((some (.add 1582 1583))))
                          (.leaf ((some (.mul 1571 14))))))))
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 1496 1576))))
                        (.leaf ((some (.add 1585 1586)))))
                      (.branch 1
                        (.leaf ((some (.neg 1563))))
                        (.branch 1
                          (.leaf ((some (.add 1587 1588))))
                          (.leaf ((some (.mul 1576 515)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 1496 1581))))
                        (.leaf ((some (.add 1590 1591)))))
                      (.branch 1
                        (.leaf ((some (.neg 1568))))
                        (.branch 1
                          (.leaf ((some (.add 1592 1593))))
                          (.leaf ((some (.mul 1496 1584)))))))))
                (.branch 10
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.neg 1571))))
                        (.leaf ((some (.add 1595 1596)))))
                      (.branch 1
                        (.leaf ((some (.mul 1584 14))))
                        (.branch 1
                          (.leaf ((some (.mul 1496 1589))))
                          (.leaf ((some (.add 1598 1599)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.neg 1576))))
                        (.leaf ((some (.add 1600 1601)))))
                      (.branch 1
                        (.leaf ((some (.mul 1589 515))))
                        (.branch 1
                          (.leaf ((some (.mul 1496 1594))))
                          (.leaf ((some (.add 1603 1604))))))))
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.neg 1581))))
                        (.leaf ((some (.add 1605 1606)))))
                      (.branch 1
                        (.leaf ((some (.mul 1496 1597))))
                        (.branch 1
                          (.leaf ((some (.neg 1584))))
                          (.leaf ((some (.add 1608 1609)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 1597 14))))
                        (.leaf ((some (.mul 1496 1602)))))
                      (.branch 1
                        (.leaf ((some (.add 1611 1612))))
                        (.branch 1
                          (.leaf ((some (.neg 1589))))
                          (.leaf ((some (.add 1613 1614))))))))))
              (.branch 20
                (.branch 10
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 1602 515))))
                        (.leaf ((some (.mul 1496 1607)))))
                      (.branch 1
                        (.leaf ((some (.add 1616 1617))))
                        (.branch 1
                          (.leaf ((some (.neg 1594))))
                          (.leaf ((some (.add 1618 1619)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 1495 3))))
                        (.leaf ((some (.mul 45 1621)))))
                      (.branch 1
                        (.leaf ((some (.add 1622 649))))
                        (.branch 1
                          (.leaf ((some (.mul 48 1621))))
                          (.leaf ((some (.add 651 1624))))))))
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 644 1623))))
                        (.leaf ((some (.add 645 1625)))))
                      (.branch 1
                        (.leaf ((some (.mul 1498 3))))
                        (.branch 1
                          (.leaf ((some (.mul 59 1628))))
                          (.leaf ((some (.add 1629 659)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 62 1628))))
                        (.leaf ((some (.add 661 1631)))))
                      (.branch 1
                        (.leaf ((some (.add 1626 1630))))
                        (.branch 1
                          (.leaf ((some (.add 1627 1632))))
                          (.leaf ((some (.mul 1508 3)))))))))
                (.branch 10
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 80 1635))))
                        (.leaf ((some (.add 1636 669)))))
                      (.branch 1
                        (.leaf ((some (.mul 83 1635))))
                        (.branch 1
                          (.leaf ((some (.add 671 1638))))
                          (.leaf ((some (.add 1633 1637)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1634 1639))))
                        (.leaf ((some (.mul 1519 3)))))
                      (.branch 1
                        (.leaf ((some (.mul 108 1642))))
                        (.branch 1
                          (.leaf ((some (.add 1643 679))))
                          (.leaf ((some (.mul 111 1642))))))))
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 681 1645))))
                        (.leaf ((some (.add 1640 1644)))))
                      (.branch 1
                        (.leaf ((some (.add 1641 1646))))
                        (.branch 1
                          (.leaf ((some (.mul 1532 3))))
                          (.leaf ((some (.mul 143 1649)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1650 689))))
                        (.leaf ((some (.mul 146 1649)))))
                      (.branch 1
                        (.leaf ((some (.add 691 1652))))
                        (.branch 1
                          (.leaf ((some (.add 1647 1651))))
                          (.leaf ((some (.add 1648 1653)))))))))))
            (.branch 39
              (.branch 19
                (.branch 9
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 1545 3))))
                        (.leaf ((some (.mul 185 1656)))))
                      (.branch 1
                        (.leaf ((some (.add 1657 699))))
                        (.leaf ((some (.mul 188 1656))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 701 1659))))
                        (.leaf ((some (.add 1654 1658)))))
                      (.branch 1
                        (.leaf ((some (.add 1655 1660))))
                        (.branch 1
                          (.leaf ((some (.mul 1558 3))))
                          (.leaf ((some (.mul 234 1663))))))))
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1664 709))))
                        (.leaf ((some (.mul 237 1663)))))
                      (.branch 1
                        (.leaf ((some (.add 711 1666))))
                        (.branch 1
                          (.leaf ((some (.add 1661 1665))))
                          (.leaf ((some (.add 1662 1667)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 1571 3))))
                        (.leaf ((some (.mul 290 1670)))))
                      (.branch 1
                        (.leaf ((some (.add 1671 719))))
                        (.branch 1
                          (.leaf ((some (.mul 293 1670))))
                          (.leaf ((some (.add 721 1673)))))))))
                (.branch 10
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1668 1672))))
                        (.leaf ((some (.add 1669 1674)))))
                      (.branch 1
                        (.leaf ((some (.mul 1584 3))))
                        (.branch 1
                          (.leaf ((some (.mul 353 1677))))
                          (.leaf ((some (.add 1678 729)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 356 1677))))
                        (.leaf ((some (.add 731 1680)))))
                      (.branch 1
                        (.leaf ((some (.add 1675 1679))))
                        (.branch 1
                          (.leaf ((some (.add 1676 1681))))
                          (.leaf ((some (.mul 1597 3))))))))
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 423 1684))))
                        (.leaf ((some (.add 1685 739)))))
                      (.branch 1
                        (.leaf ((some (.mul 426 1684))))
                        (.branch 1
                          (.leaf ((some (.add 741 1687))))
                          (.leaf ((some (.add 1682 1686)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1683 1688))))
                        (.leaf ((some (.mul 1610 3)))))
                      (.branch 1
                        (.leaf ((some (.mul 500 1691))))
                        (.branch 1
                          (.leaf ((some (.add 1692 749))))
                          (.leaf ((some (.mul 503 1691))))))))))
              (.branch 20
                (.branch 10
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 751 1694))))
                        (.leaf ((some (.add 1689 1693)))))
                      (.branch 1
                        (.leaf ((some (.add 1690 1695))))
                        (.branch 1
                          (.leaf ((some (.input 15))))
                          (.leaf ((some (.add 1696 1698)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.input 16))))
                        (.leaf ((some (.add 1697 1700)))))
                      (.branch 1
                        (.leaf ((some (.mul 3 1621))))
                        (.branch 1
                          (.leaf ((some (.add 1702 639))))
                          (.leaf ((some (.mul 4 1621))))))))
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 641 1704))))
                        (.leaf ((some (.add 764 1703)))))
                      (.branch 1
                        (.leaf ((some (.add 765 1705))))
                        (.branch 1
                          (.leaf ((some (.mul 1498 23))))
                          (.leaf ((some (.mul 52 1708)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1709 775))))
                        (.leaf ((some (.mul 55 1708)))))
                      (.branch 1
                        (.leaf ((some (.add 777 1711))))
                        (.branch 1
                          (.leaf ((some (.add 1706 1710))))
                          (.leaf ((some (.add 1707 1712)))))))))
                (.branch 10
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 1508 782))))
                        (.leaf ((some (.mul 73 1715)))))
                      (.branch 1
                        (.leaf ((some (.add 1716 786))))
                        (.branch 1
                          (.leaf ((some (.mul 76 1715))))
                          (.leaf ((some (.add 788 1718)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1713 1717))))
                        (.leaf ((some (.add 1714 1719)))))
                      (.branch 1
                        (.leaf ((some (.mul 1519 793))))
                        (.branch 1
                          (.leaf ((some (.mul 101 1722))))
                          (.leaf ((some (.add 1723 797))))))))
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 104 1722))))
                        (.leaf ((some (.add 799 1725)))))
                      (.branch 1
                        (.leaf ((some (.add 1720 1724))))
                        (.branch 1
                          (.leaf ((some (.add 1721 1726))))
                          (.leaf ((some (.mul 1532 804)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 136 1729))))
                        (.leaf ((some (.add 1730 808)))))
                      (.branch 1
                        (.leaf ((some (.mul 139 1729))))
                        (.branch 1
                          (.leaf ((some (.add 810 1732))))
                          (.leaf ((some (.add 1727 1731))))))))))))
          (.branch 79
            (.branch 39
              (.branch 19
                (.branch 9
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1728 1733))))
                        (.leaf ((some (.mul 1545 815)))))
                      (.branch 1
                        (.leaf ((some (.mul 178 1736))))
                        (.leaf ((some (.add 1737 819))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 181 1736))))
                        (.leaf ((some (.add 821 1739)))))
                      (.branch 1
                        (.leaf ((some (.add 1734 1738))))
                        (.branch 1
                          (.leaf ((some (.add 1735 1740))))
                          (.leaf ((some (.mul 1558 826))))))))
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 227 1743))))
                        (.leaf ((some (.add 1744 830)))))
                      (.branch 1
                        (.leaf ((some (.mul 230 1743))))
                        (.branch 1
                          (.leaf ((some (.add 832 1746))))
                          (.leaf ((some (.add 1741 1745)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1742 1747))))
                        (.leaf ((some (.mul 1571 837)))))
                      (.branch 1
                        (.leaf ((some (.mul 283 1750))))
                        (.branch 1
                          (.leaf ((some (.add 1751 841))))
                          (.leaf ((some (.mul 286 1750)))))))))
                (.branch 10
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 843 1753))))
                        (.leaf ((some (.add 1748 1752)))))
                      (.branch 1
                        (.leaf ((some (.add 1749 1754))))
                        (.branch 1
                          (.leaf ((some (.mul 1584 848))))
                          (.leaf ((some (.mul 346 1757)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1758 852))))
                        (.leaf ((some (.mul 349 1757)))))
                      (.branch 1
                        (.leaf ((some (.add 854 1760))))
                        (.branch 1
                          (.leaf ((some (.add 1755 1759))))
                          (.leaf ((some (.add 1756 1761))))))))
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 1597 859))))
                        (.leaf ((some (.mul 416 1764)))))
                      (.branch 1
                        (.leaf ((some (.add 1765 863))))
                        (.branch 1
                          (.leaf ((some (.mul 419 1764))))
                          (.leaf ((some (.add 865 1767)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1762 1766))))
                        (.leaf ((some (.add 1763 1768)))))
                      (.branch 1
                        (.leaf ((some (.mul 1610 870))))
                        (.branch 1
                          (.leaf ((some (.mul 493 1771))))
                          (.leaf ((some (.add 1772 874))))))))))
              (.branch 20
                (.branch 10
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 496 1771))))
                        (.leaf ((some (.add 876 1774)))))
                      (.branch 1
                        (.leaf ((some (.add 1769 1773))))
                        (.branch 1
                          (.leaf ((some (.add 1770 1775))))
                          (.leaf ((some (.input 17)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1776 1778))))
                        (.leaf ((some (.input 18)))))
                      (.branch 1
                        (.leaf ((some (.add 1777 1780))))
                        (.branch 1
                          (.leaf ((some (.mul 1502 3))))
                          (.leaf ((some (.mul 59 1782))))))))
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1783 659))))
                        (.leaf ((some (.mul 62 1782)))))
                      (.branch 1
                        (.leaf ((some (.add 661 1785))))
                        (.branch 1
                          (.leaf ((some (.add 897 1784))))
                          (.leaf ((some (.add 898 1786)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 1512 3))))
                        (.leaf ((some (.mul 80 1789)))))
                      (.branch 1
                        (.leaf ((some (.add 1790 669))))
                        (.branch 1
                          (.leaf ((some (.mul 83 1789))))
                          (.leaf ((some (.add 671 1792)))))))))
                (.branch 10
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1787 1791))))
                        (.leaf ((some (.add 1788 1793)))))
                      (.branch 1
                        (.leaf ((some (.mul 1524 3))))
                        (.branch 1
                          (.leaf ((some (.mul 108 1796))))
                          (.leaf ((some (.add 1797 679)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 111 1796))))
                        (.leaf ((some (.add 681 1799)))))
                      (.branch 1
                        (.leaf ((some (.add 1794 1798))))
                        (.branch 1
                          (.leaf ((some (.add 1795 1800))))
                          (.leaf ((some (.mul 1537 3))))))))
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 143 1803))))
                        (.leaf ((some (.add 1804 689)))))
                      (.branch 1
                        (.leaf ((some (.mul 146 1803))))
                        (.branch 1
                          (.leaf ((some (.add 691 1806))))
                          (.leaf ((some (.add 1801 1805)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1802 1807))))
                        (.leaf ((some (.mul 1550 3)))))
                      (.branch 1
                        (.leaf ((some (.mul 185 1810))))
                        (.branch 1
                          (.leaf ((some (.add 1811 699))))
                          (.leaf ((some (.mul 188 1810)))))))))))
            (.branch 39
              (.branch 19
                (.branch 9
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 701 1813))))
                        (.leaf ((some (.add 1808 1812)))))
                      (.branch 1
                        (.leaf ((some (.add 1809 1814))))
                        (.leaf ((some (.mul 1563 3))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 234 1817))))
                        (.leaf ((some (.add 1818 709)))))
                      (.branch 1
                        (.leaf ((some (.mul 237 1817))))
                        (.branch 1
                          (.leaf ((some (.add 711 1820))))
                          (.leaf ((some (.add 1815 1819))))))))
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1816 1821))))
                        (.leaf ((some (.mul 1576 3)))))
                      (.branch 1
                        (.leaf ((some (.mul 290 1824))))
                        (.branch 1
                          (.leaf ((some (.add 1825 719))))
                          (.leaf ((some (.mul 293 1824)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 721 1827))))
                        (.leaf ((some (.add 1822 1826)))))
                      (.branch 1
                        (.leaf ((some (.add 1823 1828))))
                        (.branch 1
                          (.leaf ((some (.mul 1589 3))))
                          (.leaf ((some (.mul 353 1831)))))))))
                (.branch 10
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1832 729))))
                        (.leaf ((some (.mul 356 1831)))))
                      (.branch 1
                        (.leaf ((some (.add 731 1834))))
                        (.branch 1
                          (.leaf ((some (.add 1829 1833))))
                          (.leaf ((some (.add 1830 1835)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 1602 3))))
                        (.leaf ((some (.mul 423 1838)))))
                      (.branch 1
                        (.leaf ((some (.add 1839 739))))
                        (.branch 1
                          (.leaf ((some (.mul 426 1838))))
                          (.leaf ((some (.add 741 1841))))))))
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1836 1840))))
                        (.leaf ((some (.add 1837 1842)))))
                      (.branch 1
                        (.leaf ((some (.mul 1615 3))))
                        (.branch 1
                          (.leaf ((some (.mul 500 1845))))
                          (.leaf ((some (.add 1846 749)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 503 1845))))
                        (.leaf ((some (.add 751 1848)))))
                      (.branch 1
                        (.leaf ((some (.add 1843 1847))))
                        (.branch 1
                          (.leaf ((some (.add 1844 1849))))
                          (.leaf ((some (.input 19))))))))))
              (.branch 20
                (.branch 10
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1850 1852))))
                        (.leaf ((some (.input 20)))))
                      (.branch 1
                        (.leaf ((some (.add 1851 1854))))
                        (.branch 1
                          (.leaf ((some (.mul 1495 4))))
                          (.leaf ((some (.mul 3 1856)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1857 639))))
                        (.leaf ((some (.mul 4 1856)))))
                      (.branch 1
                        (.leaf ((some (.add 641 1859))))
                        (.branch 1
                          (.leaf ((some (.add 764 1858))))
                          (.leaf ((some (.add 765 1860))))))))
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 1498 782))))
                        (.leaf ((some (.mul 45 1863)))))
                      (.branch 1
                        (.leaf ((some (.add 1864 649))))
                        (.branch 1
                          (.leaf ((some (.mul 48 1863))))
                          (.leaf ((some (.add 651 1866)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1861 1865))))
                        (.leaf ((some (.add 1862 1867)))))
                      (.branch 1
                        (.leaf ((some (.mul 1508 987))))
                        (.branch 1
                          (.leaf ((some (.mul 66 1870))))
                          (.leaf ((some (.add 1871 991)))))))))
                (.branch 10
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 69 1870))))
                        (.leaf ((some (.add 993 1873)))))
                      (.branch 1
                        (.leaf ((some (.add 1868 1872))))
                        (.branch 1
                          (.leaf ((some (.add 1869 1874))))
                          (.leaf ((some (.mul 1519 998)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 94 1877))))
                        (.leaf ((some (.add 1878 1002)))))
                      (.branch 1
                        (.leaf ((some (.mul 97 1877))))
                        (.branch 1
                          (.leaf ((some (.add 1004 1880))))
                          (.leaf ((some (.add 1875 1879))))))))
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1876 1881))))
                        (.leaf ((some (.mul 1532 1009)))))
                      (.branch 1
                        (.leaf ((some (.mul 129 1884))))
                        (.branch 1
                          (.leaf ((some (.add 1885 1013))))
                          (.leaf ((some (.mul 132 1884)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1015 1887))))
                        (.leaf ((some (.add 1882 1886)))))
                      (.branch 1
                        (.leaf ((some (.add 1883 1888))))
                        (.branch 1
                          (.leaf ((some (.mul 1545 1020))))
                          (.leaf ((some (.mul 171 1891))))))))))))))
      (.branch 315
        (.branch 157
          (.branch 78
            (.branch 39
              (.branch 19
                (.branch 9
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1892 1024))))
                        (.leaf ((some (.mul 174 1891)))))
                      (.branch 1
                        (.leaf ((some (.add 1026 1894))))
                        (.leaf ((some (.add 1889 1893))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1890 1895))))
                        (.leaf ((some (.mul 1558 1031)))))
                      (.branch 1
                        (.leaf ((some (.mul 220 1898))))
                        (.branch 1
                          (.leaf ((some (.add 1899 1035))))
                          (.leaf ((some (.mul 223 1898))))))))
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1037 1901))))
                        (.leaf ((some (.add 1896 1900)))))
                      (.branch 1
                        (.leaf ((some (.add 1897 1902))))
                        (.branch 1
                          (.leaf ((some (.mul 1571 1042))))
                          (.leaf ((some (.mul 276 1905)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1906 1046))))
                        (.leaf ((some (.mul 279 1905)))))
                      (.branch 1
                        (.leaf ((some (.add 1048 1908))))
                        (.branch 1
                          (.leaf ((some (.add 1903 1907))))
                          (.leaf ((some (.add 1904 1909)))))))))
                (.branch 10
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 1584 1053))))
                        (.leaf ((some (.mul 339 1912)))))
                      (.branch 1
                        (.leaf ((some (.add 1913 1057))))
                        (.branch 1
                          (.leaf ((some (.mul 342 1912))))
                          (.leaf ((some (.add 1059 1915)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1910 1914))))
                        (.leaf ((some (.add 1911 1916)))))
                      (.branch 1
                        (.leaf ((some (.mul 1597 1064))))
                        (.branch 1
                          (.leaf ((some (.mul 409 1919))))
                          (.leaf ((some (.add 1920 1068))))))))
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 412 1919))))
                        (.leaf ((some (.add 1070 1922)))))
                      (.branch 1
                        (.leaf ((some (.add 1917 1921))))
                        (.branch 1
                          (.leaf ((some (.add 1918 1923))))
                          (.leaf ((some (.mul 1610 1075)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 486 1926))))
                        (.leaf ((some (.add 1927 1079)))))
                      (.branch 1
                        (.leaf ((some (.mul 489 1926))))
                        (.branch 1
                          (.leaf ((some (.add 1081 1929))))
                          (.leaf ((some (.add 1924 1928))))))))))
              (.branch 19
                (.branch 9
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1925 1930))))
                        (.leaf ((some (.input 21)))))
                      (.branch 1
                        (.leaf ((some (.add 1931 1933))))
                        (.leaf ((some (.input 22))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1932 1935))))
                        (.leaf ((some (.mul 1502 23)))))
                      (.branch 1
                        (.leaf ((some (.mul 52 1937))))
                        (.branch 1
                          (.leaf ((some (.add 1938 775))))
                          (.leaf ((some (.mul 55 1937))))))))
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 777 1940))))
                        (.leaf ((some (.add 1100 1939)))))
                      (.branch 1
                        (.leaf ((some (.add 1101 1941))))
                        (.branch 1
                          (.leaf ((some (.mul 1512 782))))
                          (.leaf ((some (.mul 73 1944)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1945 786))))
                        (.leaf ((some (.mul 76 1944)))))
                      (.branch 1
                        (.leaf ((some (.add 788 1947))))
                        (.branch 1
                          (.leaf ((some (.add 1942 1946))))
                          (.leaf ((some (.add 1943 1948)))))))))
                (.branch 10
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 1524 793))))
                        (.leaf ((some (.mul 101 1951)))))
                      (.branch 1
                        (.leaf ((some (.add 1952 797))))
                        (.branch 1
                          (.leaf ((some (.mul 104 1951))))
                          (.leaf ((some (.add 799 1954)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1949 1953))))
                        (.leaf ((some (.add 1950 1955)))))
                      (.branch 1
                        (.leaf ((some (.mul 1537 804))))
                        (.branch 1
                          (.leaf ((some (.mul 136 1958))))
                          (.leaf ((some (.add 1959 808))))))))
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 139 1958))))
                        (.leaf ((some (.add 810 1961)))))
                      (.branch 1
                        (.leaf ((some (.add 1956 1960))))
                        (.branch 1
                          (.leaf ((some (.add 1957 1962))))
                          (.leaf ((some (.mul 1550 815)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 178 1965))))
                        (.leaf ((some (.add 1966 819)))))
                      (.branch 1
                        (.leaf ((some (.mul 181 1965))))
                        (.branch 1
                          (.leaf ((some (.add 821 1968))))
                          (.leaf ((some (.add 1963 1967)))))))))))
            (.branch 39
              (.branch 19
                (.branch 9
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1964 1969))))
                        (.leaf ((some (.mul 1563 826)))))
                      (.branch 1
                        (.leaf ((some (.mul 227 1972))))
                        (.leaf ((some (.add 1973 830))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 230 1972))))
                        (.leaf ((some (.add 832 1975)))))
                      (.branch 1
                        (.leaf ((some (.add 1970 1974))))
                        (.branch 1
                          (.leaf ((some (.add 1971 1976))))
                          (.leaf ((some (.mul 1576 837))))))))
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 283 1979))))
                        (.leaf ((some (.add 1980 841)))))
                      (.branch 1
                        (.leaf ((some (.mul 286 1979))))
                        (.branch 1
                          (.leaf ((some (.add 843 1982))))
                          (.leaf ((some (.add 1977 1981)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1978 1983))))
                        (.leaf ((some (.mul 1589 848)))))
                      (.branch 1
                        (.leaf ((some (.mul 346 1986))))
                        (.branch 1
                          (.leaf ((some (.add 1987 852))))
                          (.leaf ((some (.mul 349 1986)))))))))
                (.branch 10
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 854 1989))))
                        (.leaf ((some (.add 1984 1988)))))
                      (.branch 1
                        (.leaf ((some (.add 1985 1990))))
                        (.branch 1
                          (.leaf ((some (.mul 1602 859))))
                          (.leaf ((some (.mul 416 1993)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1994 863))))
                        (.leaf ((some (.mul 419 1993)))))
                      (.branch 1
                        (.leaf ((some (.add 865 1996))))
                        (.branch 1
                          (.leaf ((some (.add 1991 1995))))
                          (.leaf ((some (.add 1992 1997))))))))
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 1615 870))))
                        (.leaf ((some (.mul 493 2000)))))
                      (.branch 1
                        (.leaf ((some (.add 2001 874))))
                        (.branch 1
                          (.leaf ((some (.mul 496 2000))))
                          (.leaf ((some (.add 876 2003)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 1998 2002))))
                        (.leaf ((some (.add 1999 2004)))))
                      (.branch 1
                        (.leaf ((some (.input 23))))
                        (.branch 1
                          (.leaf ((some (.add 2005 2007))))
                          (.leaf ((some (.input 24))))))))))
              (.branch 20
                (.branch 10
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 2006 2009))))
                        (.leaf ((some (.mul 1505 3)))))
                      (.branch 1
                        (.leaf ((some (.mul 59 2011))))
                        (.branch 1
                          (.leaf ((some (.add 2012 659))))
                          (.leaf ((some (.mul 62 2011)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 661 2014))))
                        (.leaf ((some (.add 1180 2013)))))
                      (.branch 1
                        (.leaf ((some (.add 1181 2015))))
                        (.branch 1
                          (.leaf ((some (.mul 1516 3))))
                          (.leaf ((some (.mul 80 2018))))))))
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 2019 669))))
                        (.leaf ((some (.mul 83 2018)))))
                      (.branch 1
                        (.leaf ((some (.add 671 2021))))
                        (.branch 1
                          (.leaf ((some (.add 2016 2020))))
                          (.leaf ((some (.add 2017 2022)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 1529 3))))
                        (.leaf ((some (.mul 108 2025)))))
                      (.branch 1
                        (.leaf ((some (.add 2026 679))))
                        (.branch 1
                          (.leaf ((some (.mul 111 2025))))
                          (.leaf ((some (.add 681 2028)))))))))
                (.branch 10
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 2023 2027))))
                        (.leaf ((some (.add 2024 2029)))))
                      (.branch 1
                        (.leaf ((some (.mul 1542 3))))
                        (.branch 1
                          (.leaf ((some (.mul 143 2032))))
                          (.leaf ((some (.add 2033 689)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 146 2032))))
                        (.leaf ((some (.add 691 2035)))))
                      (.branch 1
                        (.leaf ((some (.add 2030 2034))))
                        (.branch 1
                          (.leaf ((some (.add 2031 2036))))
                          (.leaf ((some (.mul 1555 3))))))))
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 185 2039))))
                        (.leaf ((some (.add 2040 699)))))
                      (.branch 1
                        (.leaf ((some (.mul 188 2039))))
                        (.branch 1
                          (.leaf ((some (.add 701 2042))))
                          (.leaf ((some (.add 2037 2041)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 2038 2043))))
                        (.leaf ((some (.mul 1568 3)))))
                      (.branch 1
                        (.leaf ((some (.mul 234 2046))))
                        (.branch 1
                          (.leaf ((some (.add 2047 709))))
                          (.leaf ((some (.mul 237 2046))))))))))))
          (.branch 79
            (.branch 39
              (.branch 19
                (.branch 9
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 711 2049))))
                        (.leaf ((some (.add 2044 2048)))))
                      (.branch 1
                        (.leaf ((some (.add 2045 2050))))
                        (.leaf ((some (.mul 1581 3))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 290 2053))))
                        (.leaf ((some (.add 2054 719)))))
                      (.branch 1
                        (.leaf ((some (.mul 293 2053))))
                        (.branch 1
                          (.leaf ((some (.add 721 2056))))
                          (.leaf ((some (.add 2051 2055))))))))
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 2052 2057))))
                        (.leaf ((some (.mul 1594 3)))))
                      (.branch 1
                        (.leaf ((some (.mul 353 2060))))
                        (.branch 1
                          (.leaf ((some (.add 2061 729))))
                          (.leaf ((some (.mul 356 2060)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 731 2063))))
                        (.leaf ((some (.add 2058 2062)))))
                      (.branch 1
                        (.leaf ((some (.add 2059 2064))))
                        (.branch 1
                          (.leaf ((some (.mul 1607 3))))
                          (.leaf ((some (.mul 423 2067)))))))))
                (.branch 10
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 2068 739))))
                        (.leaf ((some (.mul 426 2067)))))
                      (.branch 1
                        (.leaf ((some (.add 741 2070))))
                        (.branch 1
                          (.leaf ((some (.add 2065 2069))))
                          (.leaf ((some (.add 2066 2071)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 1620 3))))
                        (.leaf ((some (.mul 500 2074)))))
                      (.branch 1
                        (.leaf ((some (.add 2075 749))))
                        (.branch 1
                          (.leaf ((some (.mul 503 2074))))
                          (.leaf ((some (.add 751 2077))))))))
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 2072 2076))))
                        (.leaf ((some (.add 2073 2078)))))
                      (.branch 1
                        (.leaf ((some (.input 25))))
                        (.branch 1
                          (.leaf ((some (.add 2079 2081))))
                          (.leaf ((some (.input 26)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 2080 2083))))
                        (.leaf ((some (.mul 1779 10)))))
                      (.branch 1
                        (.leaf ((some (.mul 1781 13))))
                        (.branch 1
                          (.leaf ((some (.neg 2086))))
                          (.leaf ((some (.add 2085 2087))))))))))
              (.branch 20
                (.branch 10
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 1779 13))))
                        (.leaf ((some (.mul 1781 10)))))
                      (.branch 1
                        (.leaf ((some (.add 2089 2090))))
                        (.branch 1
                          (.leaf ((some (.mul 1779 18))))
                          (.leaf ((some (.mul 1781 22)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.neg 2093))))
                        (.leaf ((some (.add 2092 2094)))))
                      (.branch 1
                        (.leaf ((some (.mul 1779 22))))
                        (.branch 1
                          (.leaf ((some (.mul 1781 18))))
                          (.leaf ((some (.add 2096 2097))))))))
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 2095 0))))
                        (.leaf ((some (.mul 2098 4)))))
                      (.branch 1
                        (.leaf ((some (.neg 2100))))
                        (.branch 1
                          (.leaf ((some (.add 2099 2101))))
                          (.leaf ((some (.mul 2095 4)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 2098 0))))
                        (.leaf ((some (.add 2103 2104)))))
                      (.branch 1
                        (.leaf ((some (.mul 1934 10))))
                        (.branch 1
                          (.leaf ((some (.mul 1936 13))))
                          (.leaf ((some (.neg 2107)))))))))
                (.branch 10
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 2106 2108))))
                        (.leaf ((some (.mul 1934 13)))))
                      (.branch 1
                        (.leaf ((some (.mul 1936 10))))
                        (.branch 1
                          (.leaf ((some (.add 2110 2111))))
                          (.leaf ((some (.mul 2109 10)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 2112 13))))
                        (.leaf ((some (.neg 2114)))))
                      (.branch 1
                        (.leaf ((some (.add 2113 2115))))
                        (.branch 1
                          (.leaf ((some (.mul 2109 13))))
                          (.leaf ((some (.mul 2112 10))))))))
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 2117 2118))))
                        (.leaf ((some (.mul 2109 18)))))
                      (.branch 1
                        (.leaf ((some (.mul 2112 22))))
                        (.branch 1
                          (.leaf ((some (.neg 2121))))
                          (.leaf ((some (.add 2120 2122)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 2109 22))))
                        (.leaf ((some (.mul 2112 18)))))
                      (.branch 1
                        (.leaf ((some (.add 2124 2125))))
                        (.branch 1
                          (.leaf ((some (.mul 2123 0))))
                          (.leaf ((some (.mul 2126 4)))))))))))
            (.branch 39
              (.branch 19
                (.branch 9
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.neg 2128))))
                        (.leaf ((some (.add 2127 2129)))))
                      (.branch 1
                        (.leaf ((some (.mul 2123 4))))
                        (.leaf ((some (.mul 2126 0))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 2131 2132))))
                        (.leaf ((some (.add 2130 2095)))))
                      (.branch 1
                        (.leaf ((some (.add 2133 2098))))
                        (.branch 1
                          (.leaf ((some (.mul 1934 18))))
                          (.leaf ((some (.mul 1936 22))))))))
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.neg 2137))))
                        (.leaf ((some (.add 2136 2138)))))
                      (.branch 1
                        (.leaf ((some (.mul 1934 22))))
                        (.branch 1
                          (.leaf ((some (.mul 1936 18))))
                          (.leaf ((some (.add 2140 2141)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 2139 18))))
                        (.leaf ((some (.mul 2142 22)))))
                      (.branch 1
                        (.leaf ((some (.neg 2144))))
                        (.branch 1
                          (.leaf ((some (.add 2143 2145))))
                          (.leaf ((some (.mul 2139 22)))))))))
                (.branch 10
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 2142 18))))
                        (.leaf ((some (.add 2147 2148)))))
                      (.branch 1
                        (.leaf ((some (.mul 2146 1321))))
                        (.branch 1
                          (.leaf ((some (.mul 2149 4))))
                          (.leaf ((some (.neg 2151)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 2150 2152))))
                        (.leaf ((some (.mul 2146 4)))))
                      (.branch 1
                        (.leaf ((some (.mul 2149 1321))))
                        (.branch 1
                          (.leaf ((some (.add 2154 2155))))
                          (.leaf ((some (.mul 1779 30))))))))
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 1781 34))))
                        (.leaf ((some (.neg 2158)))))
                      (.branch 1
                        (.leaf ((some (.add 2157 2159))))
                        (.branch 1
                          (.leaf ((some (.mul 1779 34))))
                          (.leaf ((some (.mul 1781 30)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 2161 2162))))
                        (.leaf ((some (.mul 2160 0)))))
                      (.branch 1
                        (.leaf ((some (.mul 2163 4))))
                        (.branch 1
                          (.leaf ((some (.neg 2165))))
                          (.leaf ((some (.add 2164 2166))))))))))
              (.branch 20
                (.branch 10
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 2160 4))))
                        (.leaf ((some (.mul 2163 0)))))
                      (.branch 1
                        (.leaf ((some (.add 2168 2169))))
                        (.branch 1
                          (.leaf ((some (.add 2153 2167))))
                          (.leaf ((some (.add 2156 2170)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 2008 10))))
                        (.leaf ((some (.mul 2010 13)))))
                      (.branch 1
                        (.leaf ((some (.neg 2174))))
                        (.branch 1
                          (.leaf ((some (.add 2173 2175))))
                          (.leaf ((some (.mul 2008 13))))))))
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 2010 10))))
                        (.leaf ((some (.add 2177 2178)))))
                      (.branch 1
                        (.leaf ((some (.mul 2008 18))))
                        (.branch 1
                          (.leaf ((some (.mul 2010 22))))
                          (.leaf ((some (.neg 2181)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 2180 2182))))
                        (.leaf ((some (.mul 2008 22)))))
                      (.branch 1
                        (.leaf ((some (.mul 2010 18))))
                        (.branch 1
                          (.leaf ((some (.add 2184 2185))))
                          (.leaf ((some (.mul 2183 0)))))))))
                (.branch 10
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 2186 4))))
                        (.leaf ((some (.neg 2188)))))
                      (.branch 1
                        (.leaf ((some (.add 2187 2189))))
                        (.branch 1
                          (.leaf ((some (.mul 2183 4))))
                          (.leaf ((some (.mul 2186 0)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 2191 2192))))
                        (.leaf ((some (.pow 1699 2)))))
                      (.branch 1
                        (.leaf ((some (.pow 1701 2))))
                        (.branch 1
                          (.leaf ((some (.add 2194 2195))))
                          (.leaf ((some (.mul 1494 2196))))))))
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 2 515))))
                        (.leaf ((some (.neg 1701)))))
                      (.branch 1
                        (.leaf ((some (.mul 2088 1699))))
                        (.branch 1
                          (.leaf ((some (.mul 2091 2199))))
                          (.leaf ((some (.neg 2201)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 2200 2202))))
                        (.leaf ((some (.mul 2088 2199)))))
                      (.branch 1
                        (.leaf ((some (.mul 2091 1699))))
                        (.branch 1
                          (.leaf ((some (.add 2204 2205))))
                          (.leaf ((some (.mul 2198 2203)))))))))))))
        (.branch 158
          (.branch 79
            (.branch 39
              (.branch 19
                (.branch 9
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 2102 1699))))
                        (.leaf ((some (.mul 2105 2199)))))
                      (.branch 1
                        (.leaf ((some (.neg 2209))))
                        (.leaf ((some (.add 2208 2210))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 2102 2199))))
                        (.leaf ((some (.mul 2105 1699)))))
                      (.branch 1
                        (.leaf ((some (.add 2212 2213))))
                        (.branch 1
                          (.leaf ((some (.mul 2198 2211))))
                          (.leaf ((some (.mul 2196 14))))))))
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 1853 1699))))
                        (.leaf ((some (.mul 1855 2199)))))
                      (.branch 1
                        (.leaf ((some (.neg 2218))))
                        (.branch 1
                          (.leaf ((some (.add 2217 2219))))
                          (.leaf ((some (.mul 1853 2199)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 1855 1699))))
                        (.leaf ((some (.add 2221 2222)))))
                      (.branch 1
                        (.leaf ((some (.mul 2198 2220))))
                        (.branch 1
                          (.leaf ((some (.add 2216 2224))))
                          (.leaf ((some (.mul 2116 1699)))))))))
                (.branch 10
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 2119 2199))))
                        (.leaf ((some (.neg 2227)))))
                      (.branch 1
                        (.leaf ((some (.add 2226 2228))))
                        (.branch 1
                          (.leaf ((some (.mul 2116 2199))))
                          (.leaf ((some (.mul 2119 1699)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 2230 2231))))
                        (.leaf ((some (.pow 2088 2)))))
                      (.branch 1
                        (.leaf ((some (.pow 2091 2))))
                        (.branch 1
                          (.leaf ((some (.add 2233 2234))))
                          (.leaf ((some (.add 2229 2235))))))))
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 2198 2236))))
                        (.leaf ((some (.mul 2134 1699)))))
                      (.branch 1
                        (.leaf ((some (.mul 2135 2199))))
                        (.branch 1
                          (.leaf ((some (.neg 2239))))
                          (.leaf ((some (.add 2238 2240)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 2134 2199))))
                        (.leaf ((some (.mul 2135 1699)))))
                      (.branch 1
                        (.leaf ((some (.add 2242 2243))))
                        (.branch 1
                          (.leaf ((some (.neg 2105))))
                          (.leaf ((some (.mul 2088 2102))))))))))
              (.branch 20
                (.branch 10
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 2091 2245))))
                        (.leaf ((some (.neg 2247)))))
                      (.branch 1
                        (.leaf ((some (.add 2246 2248))))
                        (.branch 1
                          (.leaf ((some (.mul 2088 2245))))
                          (.leaf ((some (.mul 2091 2102)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 2250 2251))))
                        (.leaf ((some (.add 2241 2249)))))
                      (.branch 1
                        (.leaf ((some (.add 2244 2252))))
                        (.branch 1
                          (.leaf ((some (.mul 2198 2253))))
                          (.leaf ((some (.mul 2171 1699))))))))
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 2172 2199))))
                        (.leaf ((some (.neg 2257)))))
                      (.branch 1
                        (.leaf ((some (.add 2256 2258))))
                        (.branch 1
                          (.leaf ((some (.mul 2171 2199))))
                          (.leaf ((some (.mul 2172 1699)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 2260 2261))))
                        (.leaf ((some (.pow 2102 2)))))
                      (.branch 1
                        (.leaf ((some (.pow 2105 2))))
                        (.branch 1
                          (.leaf ((some (.add 2263 2264))))
                          (.leaf ((some (.add 2259 2265)))))))))
                (.branch 10
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 2198 2266))))
                        (.leaf ((some (.mul 2203 515)))))
                      (.branch 1
                        (.leaf ((some (.mul 2176 1699))))
                        (.branch 1
                          (.leaf ((some (.mul 2179 2199))))
                          (.leaf ((some (.neg 2270)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 2269 2271))))
                        (.leaf ((some (.mul 2176 2199)))))
                      (.branch 1
                        (.leaf ((some (.mul 2179 1699))))
                        (.branch 1
                          (.leaf ((some (.add 2273 2274))))
                          (.leaf ((some (.neg 1855))))))))
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 2088 1853))))
                        (.leaf ((some (.mul 2091 2276)))))
                      (.branch 1
                        (.leaf ((some (.neg 2278))))
                        (.branch 1
                          (.leaf ((some (.add 2277 2279))))
                          (.leaf ((some (.mul 2088 2276)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 2091 1853))))
                        (.leaf ((some (.add 2281 2282)))))
                      (.branch 1
                        (.leaf ((some (.add 2272 2280))))
                        (.branch 1
                          (.leaf ((some (.add 2275 2283))))
                          (.leaf ((some (.mul 2198 2284)))))))))))
            (.branch 39
              (.branch 19
                (.branch 9
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 2268 2286))))
                        (.leaf ((some (.mul 2211 515)))))
                      (.branch 1
                        (.leaf ((some (.mul 2190 1699))))
                        (.leaf ((some (.mul 2193 2199))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.neg 2290))))
                        (.leaf ((some (.add 2289 2291)))))
                      (.branch 1
                        (.leaf ((some (.mul 2190 2199))))
                        (.branch 1
                          (.leaf ((some (.mul 2193 1699))))
                          (.leaf ((some (.add 2293 2294))))))))
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 2102 1853))))
                        (.leaf ((some (.mul 2105 2276)))))
                      (.branch 1
                        (.leaf ((some (.neg 2297))))
                        (.branch 1
                          (.leaf ((some (.add 2296 2298))))
                          (.leaf ((some (.mul 2102 2276)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 2105 1853))))
                        (.leaf ((some (.add 2300 2301)))))
                      (.branch 1
                        (.leaf ((some (.add 2292 2299))))
                        (.branch 1
                          (.leaf ((some (.add 2295 2302))))
                          (.leaf ((some (.mul 2198 2303)))))))))
                (.branch 10
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 2288 2305))))
                        (.leaf ((some (.mul 2220 1479)))))
                      (.branch 1
                        (.leaf ((some (.mul 2082 1699))))
                        (.branch 1
                          (.leaf ((some (.mul 2084 2199))))
                          (.leaf ((some (.neg 2309)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 2308 2310))))
                        (.leaf ((some (.mul 2082 2199)))))
                      (.branch 1
                        (.leaf ((some (.mul 2084 1699))))
                        (.branch 1
                          (.leaf ((some (.add 2312 2313))))
                          (.leaf ((some (.pow 1853 2))))))))
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.pow 1855 2))))
                        (.leaf ((some (.add 2315 2316)))))
                      (.branch 1
                        (.leaf ((some (.add 2311 2317))))
                        (.branch 1
                          (.leaf ((some (.mul 2198 2318))))
                          (.leaf ((some (.add 2307 2319)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.neg 2197))))
                        (.leaf ((some (.add 1369 2321)))))
                      (.branch 1
                        (.leaf ((some (.mul 1379 2215))))
                        (.branch 1
                          (.leaf ((some (.mul 1387 2207))))
                          (.leaf ((some (.neg 2324))))))))))
              (.branch 20
                (.branch 10
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 2323 2325))))
                        (.leaf ((some (.neg 2207)))))
                      (.branch 1
                        (.leaf ((some (.add 1379 2327))))
                        (.branch 1
                          (.leaf ((some (.neg 2215))))
                          (.leaf ((some (.add 1387 2329)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.neg 2225))))
                        (.leaf ((some (.mul 1409 2215)))))
                      (.branch 1
                        (.leaf ((some (.mul 1379 2255))))
                        (.branch 1
                          (.leaf ((some (.add 2332 2333))))
                          (.leaf ((some (.mul 1427 2207))))))))
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.neg 2335))))
                        (.leaf ((some (.add 2334 2336)))))
                      (.branch 1
                        (.leaf ((some (.mul 1387 2237))))
                        (.branch 1
                          (.leaf ((some (.neg 2338))))
                          (.leaf ((some (.add 2337 2339)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 1427 2215))))
                        (.leaf ((some (.mul 1379 2267)))))
                      (.branch 1
                        (.leaf ((some (.add 2341 2342))))
                        (.branch 1
                          (.leaf ((some (.mul 1439 2207))))
                          (.leaf ((some (.neg 2344)))))))))
                (.branch 10
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 2343 2345))))
                        (.leaf ((some (.mul 1387 2255)))))
                      (.branch 1
                        (.leaf ((some (.neg 2347))))
                        (.branch 1
                          (.leaf ((some (.add 2346 2348))))
                          (.leaf ((some (.mul 1379 2306)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 1387 2287))))
                        (.leaf ((some (.neg 2351)))))
                      (.branch 1
                        (.leaf ((some (.add 2350 2352))))
                        (.branch 1
                          (.leaf ((some (.integer (-17829705493)))))
                          (.leaf ((some (.integer 250000000000))))))))
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.inv 2355 3))))
                        (.leaf ((some (.mul 2354 2356)))))
                      (.branch 1
                        (.leaf ((some (.mul 2225 2357))))
                        (.branch 1
                          (.leaf ((some (.add 2358 4))))
                          (.leaf ((some (.integer 48725731863)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.integer 500000000000))))
                        (.leaf ((some (.inv 2361 4)))))
                      (.branch 1
                        (.leaf ((some (.mul 2360 2362))))
                        (.branch 1
                          (.leaf ((some (.mul 2322 2363))))
                          (.leaf ((some (.add 2359 2364))))))))))))
          (.branch 79
            (.branch 39
              (.branch 19
                (.branch 9
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.integer (-2023530327)))))
                        (.leaf ((some (.mul 2366 2356)))))
                      (.branch 1
                        (.leaf ((some (.mul 2326 2367))))
                        (.leaf ((some (.add 2365 2368))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.integer (-38656117231)))))
                        (.leaf ((some (.integer 1000000000000)))))
                      (.branch 1
                        (.leaf ((some (.inv 2371 5))))
                        (.branch 1
                          (.leaf ((some (.mul 2370 2372))))
                          (.leaf ((some (.mul 2225 2373))))))))
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 2374 4))))
                        (.leaf ((some (.integer 275936830247)))))
                      (.branch 1
                        (.leaf ((some (.mul 2376 2372))))
                        (.branch 1
                          (.leaf ((some (.mul 2322 2377))))
                          (.leaf ((some (.add 2375 2378)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.integer (-4387163073)))))
                        (.leaf ((some (.mul 2380 2372)))))
                      (.branch 1
                        (.leaf ((some (.mul 2326 2381))))
                        (.branch 1
                          (.leaf ((some (.add 2379 2382))))
                          (.leaf ((some (.integer 835173041)))))))))
                (.branch 10
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.integer 125000000000))))
                        (.leaf ((some (.inv 2385 6)))))
                      (.branch 1
                        (.leaf ((some (.mul 2384 2386))))
                        (.branch 1
                          (.leaf ((some (.mul 2225 2387))))
                          (.leaf ((some (.add 2388 4)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.integer (-36843213117)))))
                        (.leaf ((some (.mul 2390 2372)))))
                      (.branch 1
                        (.leaf ((some (.mul 2322 2391))))
                        (.branch 1
                          (.leaf ((some (.add 2389 2392))))
                          (.leaf ((some (.integer 5602096937))))))))
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 2394 2356))))
                        (.leaf ((some (.mul 2326 2395)))))
                      (.branch 1
                        (.leaf ((some (.add 2393 2396))))
                        (.branch 1
                          (.leaf ((some (.mul 2287 2357))))
                          (.leaf ((some (.add 2398 4)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 2328 2363))))
                        (.leaf ((some (.add 2399 2400)))))
                      (.branch 1
                        (.leaf ((some (.mul 2340 2367))))
                        (.branch 1
                          (.leaf ((some (.add 2401 2402))))
                          (.leaf ((some (.neg 2403))))))))))
              (.branch 20
                (.branch 10
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 3 2404))))
                        (.leaf ((some (.mul 2306 2357)))))
                      (.branch 1
                        (.leaf ((some (.add 2406 4))))
                        (.branch 1
                          (.leaf ((some (.mul 2330 2363))))
                          (.leaf ((some (.add 2407 2408)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 2349 2367))))
                        (.leaf ((some (.add 2409 2410)))))
                      (.branch 1
                        (.leaf ((some (.neg 2411))))
                        (.branch 1
                          (.leaf ((some (.add 4 2412))))
                          (.leaf ((some (.mul 2320 2357))))))))
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 2414 4))))
                        (.leaf ((some (.mul 2331 2363)))))
                      (.branch 1
                        (.leaf ((some (.add 2415 2416))))
                        (.branch 1
                          (.leaf ((some (.mul 2353 2367))))
                          (.leaf ((some (.add 2417 2418)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.neg 2419))))
                        (.leaf ((some (.add 4 2420)))))
                      (.branch 1
                        (.leaf ((some (.mul 2287 2373))))
                        (.branch 1
                          (.leaf ((some (.add 2422 4))))
                          (.leaf ((some (.mul 2328 2377)))))))))
                (.branch 10
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 2423 2424))))
                        (.leaf ((some (.mul 2340 2381)))))
                      (.branch 1
                        (.leaf ((some (.add 2425 2426))))
                        (.branch 1
                          (.leaf ((some (.neg 2427))))
                          (.leaf ((some (.add 4 2428)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 2306 2373))))
                        (.leaf ((some (.add 2430 4)))))
                      (.branch 1
                        (.leaf ((some (.mul 2330 2377))))
                        (.branch 1
                          (.leaf ((some (.add 2431 2432))))
                          (.leaf ((some (.mul 2349 2381))))))))
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 2433 2434))))
                        (.leaf ((some (.neg 2435)))))
                      (.branch 1
                        (.leaf ((some (.add 3 2436))))
                        (.branch 1
                          (.leaf ((some (.mul 2320 2373))))
                          (.leaf ((some (.add 2438 4)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 2331 2377))))
                        (.leaf ((some (.add 2439 2440)))))
                      (.branch 1
                        (.leaf ((some (.mul 2353 2381))))
                        (.branch 1
                          (.leaf ((some (.add 2441 2442))))
                          (.leaf ((some (.neg 2443)))))))))))
            (.branch 39
              (.branch 19
                (.branch 9
                  (.branch 4
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 4 2444))))
                        (.leaf ((some (.mul 2287 2387)))))
                      (.branch 1
                        (.leaf ((some (.add 2446 4))))
                        (.leaf ((some (.mul 2328 2391))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 2447 2448))))
                        (.leaf ((some (.mul 2340 2395)))))
                      (.branch 1
                        (.leaf ((some (.add 2449 2450))))
                        (.branch 1
                          (.leaf ((some (.neg 2451))))
                          (.leaf ((some (.add 4 2452))))))))
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 2306 2387))))
                        (.leaf ((some (.add 2454 4)))))
                      (.branch 1
                        (.leaf ((some (.mul 2330 2391))))
                        (.branch 1
                          (.leaf ((some (.add 2455 2456))))
                          (.leaf ((some (.mul 2349 2395)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 2457 2458))))
                        (.leaf ((some (.neg 2459)))))
                      (.branch 1
                        (.leaf ((some (.add 4 2460))))
                        (.branch 1
                          (.leaf ((some (.mul 2320 2387))))
                          (.leaf ((some (.add 2462 4)))))))))
                (.branch 10
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 2331 2391))))
                        (.leaf ((some (.add 2463 2464)))))
                      (.branch 1
                        (.leaf ((some (.mul 2353 2395))))
                        (.branch 1
                          (.leaf ((some (.add 2465 2466))))
                          (.leaf ((some (.neg 2467)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 3 2468))))
                        (.leaf ((some (.integer 100000000000000000)))))
                      (.branch 1
                        (.leaf ((some (.inv 2470 7))))
                        (.branch 1
                          (.leaf ((some (.mul 3 2471))))
                          (.leaf ((some (.neg 2369))))))))
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 2472 2473))))
                        (.leaf ((some (.add 2369 2472)))))
                      (.branch 1
                        (.leaf ((some (.neg 2383))))
                        (.branch 1
                          (.leaf ((some (.add 2472 2476))))
                          (.leaf ((some (.add 2383 2472)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.neg 2397))))
                        (.leaf ((some (.add 2472 2479)))))
                      (.branch 1
                        (.leaf ((some (.add 2397 2472))))
                        (.branch 1
                          (.leaf ((some (.integer 30000))))
                          (.leaf ((some (.inv 2482 8))))))))))
              (.branch 20
                (.branch 10
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.mul 3 2483))))
                        (.leaf ((some (.neg 2405)))))
                      (.branch 1
                        (.leaf ((some (.add 2484 2485))))
                        (.branch 1
                          (.leaf ((some (.add 2405 2484))))
                          (.leaf ((some (.neg 2413)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 2484 2488))))
                        (.leaf ((some (.add 2413 2484)))))
                      (.branch 1
                        (.leaf ((some (.neg 2421))))
                        (.branch 1
                          (.leaf ((some (.add 2484 2491))))
                          (.leaf ((some (.add 2421 2484))))))))
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.neg 2429))))
                        (.leaf ((some (.add 2484 2494)))))
                      (.branch 1
                        (.leaf ((some (.add 2429 2484))))
                        (.branch 1
                          (.leaf ((some (.neg 2437))))
                          (.leaf ((some (.add 2484 2497)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 2437 2484))))
                        (.leaf ((some (.neg 2445)))))
                      (.branch 1
                        (.leaf ((some (.add 2484 2500))))
                        (.branch 1
                          (.leaf ((some (.add 2445 2484))))
                          (.leaf ((some (.neg 2453)))))))))
                (.branch 10
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.add 2484 2503))))
                        (.leaf ((some (.add 2453 2484)))))
                      (.branch 1
                        (.leaf ((some (.neg 2461))))
                        (.branch 1
                          (.leaf ((some (.add 2484 2506))))
                          (.leaf ((some (.add 2461 2484)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.neg 2469))))
                        (.leaf ((some (.add 2484 2509)))))
                      (.branch 1
                        (.leaf ((some (.add 2469 2484))))
                        (.branch 1
                          (.leaf ((some (.integer 7303167357362041))))
                          (.leaf ((some (.integer 2500000000000000))))))))
                  (.branch 5
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.inv 2513 9))))
                        (.leaf ((some (.mul 2512 2514)))))
                      (.branch 1
                        (.leaf ((some (.neg 2515))))
                        (.branch 1
                          (.leaf ((some (.add 1369 2516))))
                          (.leaf ((some (.integer 29212669771282449)))))))
                    (.branch 2
                      (.branch 1
                        (.leaf ((some (.integer 10000000000000000))))
                        (.leaf ((some (.inv 2519 10)))))
                      (.branch 1
                        (.leaf ((some (.mul 2518 2520))))
                        (.branch 1
                          (.leaf ((some (.neg 1369))))
                          (.leaf ((some (.add 2521 2522))))))))))))))))

def graph : Annotated.Graph := ⟨2524,graphTable.get none⟩
theorem graph_size : graph.size = 2524 := by decide

def outputLists : Array (List ℕ) := #[
  [2474, 2475, 2477, 2478, 2480, 2481],
  [2486, 2487, 2489, 2490, 2492, 2493, 2495, 2496, 2498, 2499, 2501, 2502, 2504, 2505, 2507, 2508, 2510, 2511, 2517, 2523]]

def outputs (k : Fin 2) : List ℕ := (outputLists[k.val]?).getD []

def parameterRanges : Array (Array (ℚ × ℚ)) := #[
  #[((280254492427389197 / 1000000000000000000),(280254492427389197 / 1000000000000000000)), ((86920350939993147 / 200000000000000000),(86920350939993147 / 200000000000000000)), ((638040014212835629 / 1000000000000000000),(638040014212835629 / 1000000000000000000))],
  #[((280254492327389197 / 1000000000000000000),(280254492527389197 / 1000000000000000000)), ((86920350919993147 / 200000000000000000),(86920350959993147 / 200000000000000000)), ((638040014112835629 / 1000000000000000000),(638040014312835629 / 1000000000000000000))]
]

def parameterRange (k : Fin 2) (i : Fin 3) : ℚ × ℚ :=
  (((parameterRanges[k.val]?).getD #[])[i.val]?).getD (0,0)

def allInputs : Array (Array RE) := #[
  #[⟨372522117278977424971827592177793504, 1⟩, ⟨577684819364443096158601162565701377, 1⟩, ⟨848100649322706741103659195916135729, 1⟩, ⟨0, 1329227995785⟩, ⟨0, 1329227995785⟩, ⟨0, 1329227995785⟩, ⟨0, 1329227995785⟩, ⟨0, 1329227995785⟩, ⟨0, 1329227995785⟩, ⟨0, 1329227995785⟩, ⟨0, 1329227995785⟩, ⟨0, 1329227995785⟩, ⟨0, 1329227995785⟩, ⟨0, 1329227995785⟩, ⟨0, 1329227995785⟩, ⟨0, 1329227995785⟩, ⟨0, 1329227995785⟩, ⟨0, 1329227995785⟩, ⟨0, 1329227995785⟩, ⟨0, 1329227995785⟩, ⟨0, 1329227995785⟩, ⟨0, 1329227995785⟩, ⟨0, 1329227995785⟩, ⟨0, 1329227995785⟩, ⟨0, 1329227995785⟩, ⟨0, 1329227995785⟩, ⟨0, 1329227995785⟩],
  #[⟨372522117278977424971827592177793504, 132922799578491587290380707⟩, ⟨577684819364443096158601162565701377, 132922799578491587290380707⟩, ⟨848100649322706741103659195916135729, 132922799578491587290380707⟩, ⟨0, 1329227995785⟩, ⟨0, 1329227995785⟩, ⟨0, 1329227995785⟩, ⟨0, 1329227995785⟩, ⟨0, 1329227995785⟩, ⟨0, 1329227995785⟩, ⟨0, 1329227995785⟩, ⟨0, 1329227995785⟩, ⟨0, 1329227995785⟩, ⟨0, 1329227995785⟩, ⟨0, 1329227995785⟩, ⟨0, 1329227995785⟩, ⟨0, 1329227995785⟩, ⟨0, 1329227995785⟩, ⟨0, 1329227995785⟩, ⟨0, 1329227995785⟩, ⟨0, 1329227995785⟩, ⟨0, 1329227995785⟩, ⟨0, 1329227995785⟩, ⟨0, 1329227995785⟩, ⟨0, 1329227995785⟩, ⟨0, 1329227995785⟩, ⟨0, 1329227995785⟩, ⟨0, 1329227995785⟩]
]

def allWitnesses : Array (Array RE) := #[
  #[⟨1118051835183165723746926190687917931, 3⟩, ⟨940425502713166876807428762107463967, 6⟩, ⟨791018894046558308762019713035169691, 7⟩, ⟨5316911983139663491615228, 1⟩, ⟨2658455991569831745807614, 1⟩, ⟨1329227995784915872903807, 1⟩, ⟨10633823966279326983230456, 1⟩, ⟨13292279957849158729, 1⟩, ⟨44307599859497195763460235342678, 1⟩, ⟨531691198313966349161, 1⟩, ⟨132922799578491587290, 1⟩],
  #[⟨1118051835183165723752902455035957387, 81742114738152197382483965⟩, ⟨940425502713166876827535992299852835, 137511279762231393520174460⟩, ⟨791018894046558308800073442570254671, 173497028940526162064892348⟩, ⟨5316911983139663491615228, 1⟩, ⟨2658455991569831745807614, 1⟩, ⟨1329227995784915872903807, 1⟩, ⟨10633823966279326983230456, 1⟩, ⟨13292279957849158729, 1⟩, ⟨44307599859497195763460235342678, 1⟩, ⟨531691198313966349161, 1⟩, ⟨132922799578491587290, 1⟩]
]

def inputs (k : Fin 2) (i : ℕ) : RE :=
  if i < 27 then intervalRead 120 ((allInputs[k.val]?).getD #[]) i else RE.ofInt 120 0

def witnesses (k : Fin 2) : ℕ → RE := intervalRead 120 ((allWitnesses[k.val]?).getD #[])

def inputRange (k : Fin 2) (i : ℕ) : ℚ × ℚ :=
  if hi : i < 3 then parameterRange k ⟨i,hi⟩ else
  if i < 27 then (-(1/10^24),1/10^24) else (0,0)

end Erdos513.Certificates.ThetaNewton

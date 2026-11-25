import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Tactic

/-! A small computable dense-polynomial representation, with proved evaluation
soundness. Its purpose is kernel reduction of exact rational certificates,
avoiding noncomputable choices in the ordinary polynomial representation. -/

namespace Erdos513.Certificates.DensePolynomial

variable {R S : Type*} [CommRing R] [CommRing S]

def eval₂ (f : R →+* S) : List R → S → S
  | [], _ => 0
  | a::p, x => f a + x * eval₂ f p x

def add : List R → List R → List R
  | [], q => q
  | p, [] => p
  | a::p, b::q => (a+b)::add p q

def scale (a : R) : List R → List R
  | [] => []
  | b::q => (a*b)::scale a q

def mul : List R → List R → List R
  | [], _ => []
  | a::p, q => add (scale a q) (0::mul p q)

def pow (p : List R) : ℕ → List R
  | 0 => [1]
  | n+1 => mul (pow p n) p

def comp : List R → List R → List R
  | [], _ => []
  | a::p, q => add [a] (mul q (comp p q))

def sum : List (List R) → List R
  | [] => []
  | p::ps => add p (sum ps)

def pad (n : ℕ) (p : List R) : List R := p ++ List.replicate (n-p.length) 0

@[simp] theorem eval₂_add (f : R →+* S) (p q : List R) (x : S) :
    eval₂ f (add p q) x = eval₂ f p x + eval₂ f q x := by
  induction p generalizing q with
  | nil => simp [add, eval₂]
  | cons a p ih =>
    cases q with
    | nil => simp [add, eval₂]
    | cons b q => simp only [add, eval₂, map_add, ih]; ring

@[simp] theorem eval₂_scale (f : R →+* S) (a : R) (p : List R) (x : S) :
    eval₂ f (scale a p) x = f a * eval₂ f p x := by
  induction p with
  | nil => simp [scale, eval₂]
  | cons b p ih => simp only [scale, eval₂, map_mul, ih]; ring

@[simp] theorem eval₂_mul (f : R →+* S) (p q : List R) (x : S) :
    eval₂ f (mul p q) x = eval₂ f p x * eval₂ f q x := by
  induction p with
  | nil => simp [mul, eval₂]
  | cons a p ih =>
    simp only [mul, eval₂_add, eval₂_scale, eval₂, map_zero, ih]
    ring

@[simp] theorem eval₂_pow (f : R →+* S) (p : List R) (n : ℕ) (x : S) :
    eval₂ f (pow p n) x = (eval₂ f p x)^n := by
  induction n with
  | zero => simp [pow, eval₂]
  | succ n ih => simp [pow, ih, pow_succ]

@[simp] theorem eval₂_comp (f : R →+* S) (p q : List R) (x : S) :
    eval₂ f (comp p q) x = eval₂ f p (eval₂ f q x) := by
  induction p with
  | nil => simp [comp, eval₂]
  | cons a p ih => simp [comp, eval₂, ih]

@[simp] theorem eval₂_sum (f : R →+* S) (ps : List (List R)) (x : S) :
    eval₂ f (sum ps) x = (ps.map (fun p => eval₂ f p x)).sum := by
  induction ps with
  | nil => simp [sum, eval₂]
  | cons p ps ih => simp [sum, ih]

@[simp] theorem eval₂_replicate_zero (f : R →+* S) (n : ℕ) (x : S) :
    eval₂ f (List.replicate n 0) x = 0 := by
  induction n with
  | zero => simp [eval₂]
  | succ n ih => simp [List.replicate_succ, eval₂, ih]

@[simp] theorem eval₂_append_zeros (f : R →+* S) (p : List R) (n : ℕ) (x : S) :
    eval₂ f (p ++ List.replicate n 0) x = eval₂ f p x := by
  induction p with
  | nil => simp [eval₂]
  | cons a p ih => simp [eval₂, ih]

@[simp] theorem eval₂_pad (f : R →+* S) (n : ℕ) (p : List R) (x : S) :
    eval₂ f (pad n p) x = eval₂ f p x := by simp [pad]

end Erdos513.Certificates.DensePolynomial

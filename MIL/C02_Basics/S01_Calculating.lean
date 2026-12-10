module
public import MIL.Common
public import Mathlib.Basic.Real.Basic
-- An example.
example (a b c : ℝ) : a * b * c = b * (a * c) := by
  rw [mul_comm a b]
  rw [mul_assoc b a c]

-- Try these.
-- My reasoning:
-- (c * b) * a
-- = (b * c) * a     by commutativity
-- = b * (c * a)     by associativity
-- = b * (a * c)     by commutativity
example (a b c : ℝ) : c * b * a = b * (a * c) := by
  rw[mul_comm c b]
  rw[mul_assoc b c a]
  rw[mul_comm c a]

-- First solution I thought was
/-
  rw[mul_assoc a b c] but this line is wrong because it is a * (b * c) not (a * b) * c so we will use this symbol ← which means reading the expression from right to left
  rw[mul_comm a b]
  rw[mul_assoc b a c]
  so it will be like a * (b * c) -> (a * b) * c -> (b * a) * c -> b * (a * c)
-/
example (a b c : ℝ) : a * (b * c) = b * (a * c) := by
  rw[← mul_assoc a b c]
  rw[mul_comm a b]
  rw[mul_assoc b a c]

-- An example.
example (a b c : ℝ) : a * b * c = b * c * a := by
  rw [mul_assoc] -- will change (a * b) * c -> a * (b * c)
  rw [mul_comm] -- will change a * (b * c) -> (b * c) * a

/- Try doing the first of these without providing any arguments at all,
   and the second with only one argument. -/
example (a b c : ℝ) : a * (b * c) = b * (c * a) := by
  rw [mul_comm] -- (b * c) * a
  rw [mul_assoc] -- b * (c * a)

example (a b c : ℝ) : a * (b * c) = b * (a * c) := by
  rw [← mul_assoc] -- (a * b) * c
  rw [mul_comm a] -- (b * a) * c
  rw [mul_assoc] -- b * (a * c)

-- Using facts from the local context.
example (a b c d e f : ℝ) (h : a * b = c * d) (h' : e = f) : a * (b * e) = c * (d * f) := by
  rw [h'] -- a * (b * f)
  rw [← mul_assoc] -- (a * b) * f
  rw [h] -- (c * d) * f
  rw [mul_assoc] -- c * (d * f)

example (a b c d e f : ℝ) (h : b * c = e * f) : a * b * c * d = a * e * f * d := by
-- Lean parse a * b * c * d as ((a * b) * c) * d
  rw [mul_assoc a b c] -- (a * (b * c) * d)
  rw [h] -- (a * (e * f) * d)
  rw [mul_assoc a e f] -- ((a * e) * f) * d) -> a * e * f * d

example (a b c d : ℝ) (hyp : c = b * a - d) (hyp' : d = a * b) : c = 0 := by
  rw [hyp] -- (b * a) - d
  rw [hyp'] -- (b * a) - (a * b)
  rw [mul_comm] -- (a * b) - (a * b)
  rw [sub_self] -- 0 , sub_self is a theorem you will see below that a - a = 0

example (a b c d e f : ℝ) (h : a * b = c * d) (h' : e = f) : a * (b * e) = c * (d * f) := by
  rw [h', ← mul_assoc, h, mul_assoc]

section -- opening a temporary scope

variable (a b c d e f : ℝ) -- where it is defining these variables as real numbers

example (h : a * b = c * d) (h' : e = f) : a * (b * e) = c * (d * f) := by
  rw [h', ← mul_assoc, h, mul_assoc]

end -- closing the section with the variable scope here

section
variable (a b c : ℝ)

#check a -- a : ℝ
#check a + b -- a + b : ℝ
#check (a : ℝ) -- a : ℝ
#check mul_comm a b -- mul_comm a b : a * b = b * a
#check (mul_comm a b : a * b = b * a)
#check mul_assoc c a b -- mul_assoc c a b : c * b * a = c * (a * b)
#check mul_comm a -- mul_comm a : ∀ (b : ℝ), a * b = b * a
#check mul_comm -- mul_comm.{u_1} {G : Type u_1} [CommMagma G] (a b : G) : a * b = b * a

end

section
variable (a b : ℝ)

#check mul_add -- a * (b + c) = a * b + a * c
#check add_mul -- (a + b) * c = a * c + b * c
#check add_assoc -- a + b + c = a + (b + c)
#check two_mul -- 2 * n = n + n
example : (a + b) * (a + b) = a * a + 2 * (a * b) + b * b := by
  rw [mul_add, add_mul, add_mul]
  -- mul_add -> (a + b) * a + (a + b) * b
  -- add_mul -> a * a + b * a + (a + b) * b
  -- add_mul -> a * a + b * a + (a * b + b * b)
  rw [← add_assoc, add_assoc (a * a)]
  -- ← add_assoc -> (a * a + b * a) + a * b + b * b
  -- add_assoc (a * a) -> a * a + (b * a + a * b + b * b)
  rw [mul_comm b a, ← two_mul]
  -- mul_comm b a -> a * a + (a * b + a * b + b * b)
  -- ← two_mul -> a * a + 2 * (a * b) + b * b

-- so as I was writing it in comment it find a way to write it in lean
-- This helps in solving it mathematically first and then write in lean
example : (a + b) * (a + b) = a * a + 2 * (a * b) + b * b :=
  calc
    (a + b) * (a + b) = a * a + b * a + (a * b + b * b) := by
      rw [mul_add, add_mul, add_mul]
    _ = a * a + (b * a + a * b) + b * b := by -- is result given by rw [← add_assoc, add_assoc (a * a)]
      rw [← add_assoc, add_assoc (a * a)]
    _ = a * a + 2 * (a * b) + b * b := by -- is result given by rw [mul_comm b a, ← two_mul]
      rw [mul_comm b a, ← two_mul]

example : (a + b) * (a + b) = a * a + 2 * (a * b) + b * b :=
  calc
    (a + b) * (a + b) = a * a + b * a + (a * b + b * b) := by
      rw [mul_add, add_mul, add_mul]
    _ = a * a + (b * a + a * b) + b * b := by
      rw [← add_assoc, add_assoc (a * a)]
    _ = a * a + 2 * (a * b) + b * b := by
      rw [mul_comm b a, ← two_mul]

end

-- Try these. For the second, use the theorems listed underneath.
section
variable (a b c d : ℝ)

example : (a + b) * (c + d) = a * c + a * d + b * c + b * d := by
  rw [add_mul] -- a * (c + d) + b * (c + d)
  rw [mul_add] -- a * c + a * d + b * (c + d)
  rw [mul_add] -- a * c + a * d + (b * c + b * d)
  rw [← add_assoc] -- a * c + a * d + b * c + b * d
-- EXAMPLES.

example (a b : ℝ) : (a + b) * (a - b) = a ^ 2 - b ^ 2 := by
  rw [add_mul] -- a * (a - b) + b * (a - b)
  rw [mul_sub] -- a * a - a * b + b * (a - b)
  rw [mul_sub] -- a * a - a * b + (b * a - b * b)
  rw [add_sub] -- a * a - a * b + b * a - b * b
  rw [mul_comm b a] -- a * a - a * b + a * b - b * b
  rw [← pow_two] -- a ^ 2 - a * b + a * b - b * b
  rw [← pow_two] -- a ^ 2 - a * b + a * b - b ^ 2
  rw [sub_add] -- a ^ 2 - (a * b - a * b) - b ^ 2
  rw [sub_self] -- a ^ 2 - 0 - b ^ 2
  rw [sub_zero] -- a ^ 2 - b ^ 2

#check add_sub
#check sub_add
#check pow_two a
#check mul_sub a b c
#check add_mul a b c
#check add_sub a b c
#check sub_sub a b c
#check sub_add a b c
#check add_zero a
#check sub_zero a
#check sub_self a


section
variable (a b c d : ℝ)

example (hyp : c = d * a + b) (hyp' : b = a * d) : c = 2 * a * d := by
  rw [hyp'] at hyp -- at tell where to apply tactic so c -> d * a + a * d
  rw [mul_comm d a] at hyp -- a * d + a * d it updated the hyp
  rw [← two_mul (a * d)] at hyp -- 2 * (a * d)
  rw [← mul_assoc 2 a d] at hyp -- 2 * a * d
  exact hyp -- hyp is exactly what is asked to prove

/-
ring is a tactic: an automatic proof tool from Mathlib. It proves any equation that holds just by the algebra rules of a commutative ring:
addition and multiplication can be done in any order (commutativity)
brackets can be regrouped (associativity)
multiplication spreads over addition (distributivity)
the special numbers 0 and 1 behave as usual
-/
example : c * b * a = b * (a * c) := by
  ring

example : (a + b) * (a + b) = a * a + 2 * (a * b) + b * b := by
  ring

example : (a + b) * (a - b) = a ^ 2 - b ^ 2 := by
  ring

example (hyp : c = d * a + b) (hyp' : b = a * d) : c = 2 * a * d := by
  rw [hyp, hyp']
  ring

end

example (a b c : ℕ) (h : a + b = c) : (a + b) * (a + b) = a * c + b * c := by
  nth_rw 2 [h]
  rw [add_mul]

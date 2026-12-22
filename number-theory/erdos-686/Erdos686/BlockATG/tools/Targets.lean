/-
Copyright 2025 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/- The statements for the first two questions were extracted from
google-deepmind/formal-conjectures d4399c9755950c03b62b547218037120d8d73865,
FormalConjectures/ErdosProblems/686.lean, then negated.
The remaining three targets are independent mathematical statements.
This file imports only mathlib. -/
set_option autoImplicit false

def Main686 : Prop :=
  ¬ (∀ N ≥ (2 : ℕ), ∃ᵉ (k ≥ 2) (n : ℕ) (m ≥ n + k),
      (N : ℚ) = (∏ i ∈ Finset.Icc 1 k, (m + i)) / (∏ i ∈ Finset.Icc 1 k, (n + i)))

def Square686 : Prop :=
  ¬ (∀ N ≥ (2 : ℕ),  (IsSquare N) → ∃ᵉ (k ≥ 2) (n : ℕ) (m ≥ n + k),
      (N : ℚ) = (∏ i ∈ Finset.Icc 1 k, (m + i)) / (∏ i ∈ Finset.Icc 1 k, (n + i)))

def Progression686 : Prop :=
  ∃ M : ℕ, 0 < M ∧ ∀ p : ℕ, p.Prime → ∀ r : ℕ, 0 < r →
    ¬ ∃ᵉ (k ≥ 2) (n : ℕ) (m ≥ n+k),
      ((p^(2*M*r) : ℕ):ℚ) =
        (∏ i ∈ Finset.Icc 1 k, (m+i)) / (∏ i ∈ Finset.Icc 1 k, (n+i))

def ManyFactors : Prop :=
  ∀ R : ℕ, ∃ K : ℕ, ∀ N k n m : ℕ, 2 ≤ k → K ≤ k → n+k ≤ m →
    (N : ℚ) = (∏ i ∈ Finset.Icc 1 k, (m+i)) / (∏ i ∈ Finset.Icc 1 k, (n+i)) →
    R < N.primeFactors.card

def DivisorBound : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ N a k b l : ℕ, C ≤ k → k ≤ l → k ≤ a → l ≤ b →
    (a+l ≤ b ∨ b+k ≤ a) → N ∣ a.descFactorial k → N ∣ b.descFactorial l →
    N^(2*C+1) ≤ ((2*l)^l * a.descFactorial k * b.descFactorial l)^C

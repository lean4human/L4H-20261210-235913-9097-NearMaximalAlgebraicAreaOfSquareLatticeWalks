import Mathlib

-- The four pairs represent right, left, up, and down in that order.
def a385672AreaFrom : ℤ → List (Bool × Bool) → ℤ
  | _, [] => 0
  | y, (false, false) :: w => y + a385672AreaFrom y w
  | y, (false, true) :: w => -y + a385672AreaFrom y w
  | y, (true, false) :: w => a385672AreaFrom (y + 1) w
  | y, (true, true) :: w => a385672AreaFrom (y - 1) w

def a385672WalkCount (length : ℕ) (area : ℤ) : ℕ :=
  (Finset.univ.filter fun w : Fin length → Bool × Bool =>
    a385672AreaFrom 0 (List.ofFn w) = area).card

def a385672PartitionCount (m : ℕ) : ℕ :=
  Fintype.card m.Partition

def a385672EvenCoefficient (k : ℕ) : ℕ :=
  a385672PartitionCount k +
    2 * ∑ j ∈ (Finset.Icc 1 k).filter (fun j => j ^ 2 ≤ k),
      a385672PartitionCount (k - j ^ 2)

def a385672OddCoefficient (k : ℕ) : ℕ :=
  ∑ j ∈ (Finset.Icc 1 (k + 1)).filter (fun j => j ^ 2 - j ≤ k),
    a385672PartitionCount (k - (j ^ 2 - j))

def wishpool_target_prop : Prop :=
  ∀ n k : ℕ, k < n →
    a385672WalkCount (2 * n) ((n : ℤ) ^ 2 - k) = 2 * a385672EvenCoefficient k ∧
      a385672WalkCount (2 * n + 1) ((n : ℤ) ^ 2 + n - k) =
        4 * a385672OddCoefficient k

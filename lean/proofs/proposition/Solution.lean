-- trureturing-ref: 5f1bb01d92f79c036c93b564d2a7931573620ef4
import Target
import D5.S3.Combinatorics.LatticeWalkNearMaximalArea

open D5.S3.Combinatorics.LatticeWalkNearMaximalArea

private def decodeStep : Bool × Bool → Step
  | (false, false) => .right
  | (false, true) => .left
  | (true, false) => .up
  | (true, true) => .down

private def encodeStep : Step → Bool × Bool
  | .right => (false, false)
  | .left => (false, true)
  | .up => (true, false)
  | .down => (true, true)

private theorem encodeStep_decodeStep (s : Bool × Bool) : encodeStep (decodeStep s) = s := by
  rcases s with ⟨x, y⟩
  cases x <;> cases y <;> rfl

private theorem decodeStep_encodeStep (s : Step) : decodeStep (encodeStep s) = s := by
  cases s <;> rfl

private theorem encodedArea_eq (y : ℤ) (w : List (Bool × Bool)) :
    a385672AreaFrom y w = areaFrom y (w.map decodeStep) := by
  induction w generalizing y with
  | nil => rfl
  | cons step walk ih =>
    rcases step with ⟨x, z⟩
    cases x <;> cases z <;>
      simp only [List.map_cons, decodeStep, a385672AreaFrom, areaFrom, ih]

private theorem encodedWalkCount_eq (length : ℕ) (a : ℤ) :
    a385672WalkCount length a = walkCount length a := by
  have decodedArea (w : Fin length → Bool × Bool) :
      area (List.ofFn (decodeStep ∘ w)) = a385672AreaFrom 0 (List.ofFn w) := by
    rw [← List.map_ofFn]
    exact (encodedArea_eq 0 (List.ofFn w)).symm
  unfold a385672WalkCount walkCount
  refine Finset.card_bij' (fun w _ => decodeStep ∘ w) (fun w _ => encodeStep ∘ w) ?_ ?_ ?_ ?_
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    rwa [decodedArea]
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    have recovered : decodeStep ∘ (encodeStep ∘ w) = w := by
      funext i
      exact decodeStep_encodeStep (w i)
    rwa [← decodedArea, recovered]
  · intro w _
    funext i
    exact encodeStep_decodeStep (w i)
  · intro w _
    funext i
    exact decodeStep_encodeStep (w i)

theorem wishpool_solution : wishpool_target_prop := by
  simpa only [wishpool_target_prop, encodedWalkCount_eq, a385672EvenCoefficient,
    a385672OddCoefficient, a385672PartitionCount, a029552, a098613, partitionCount, claim] using
    D5.S3.Combinatorics.LatticeWalkNearMaximalArea.result

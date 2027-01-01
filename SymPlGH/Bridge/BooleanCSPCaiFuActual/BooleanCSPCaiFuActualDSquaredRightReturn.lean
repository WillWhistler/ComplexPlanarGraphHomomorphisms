module

public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualDSquaredAdjacentJoin
public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualTernaryParityTransfer
public import SymPlGH.Bridge.PaletteActual.PaletteActualBoundaryMirrorTurnWord

/-!
# Return the exposed D-squared ports to the right shore

The adjacent D-squared join leaves its two new ports on the left.
Two unit equality collars turn exactly those ports rightward. A final
ordinary boundary rotation restores the source order. This changes
neither the tensor nor the D-squared scalar.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core.CaiFu

variable {K : Type} [Field K] {palette : Palette K 2}

private theorem mixedPair_turnTwo_word (n : ℕ)
    (caps : ActualEqualityCaps palette)
    (mixed : PaletteFormalBoundary palette
      (Fin.append (fun _ : Fin n => false)
        (fun _ : Fin 2 => true))) :
    ((⟨_, mixed⟩ : ActualWordBoundary palette (n + 2)).turnRotateN
      caps 2).word = (fun _ => false) := by
  let word := Fin.append (fun _ : Fin n => false)
    (fun _ : Fin 2 => true)
  have hleft (i : Fin (n + 2)) (hi : i.val < n) :
      word i = false := by
    have heq : i = Fin.castAdd 2 (⟨i.val, hi⟩ : Fin n) :=
      Fin.ext rfl
    rw [heq]
    exact Fin.append_left _ _ _
  have hright (i : Fin (n + 2)) (hi : n ≤ i.val) :
      word i = true := by
    have heq : i = Fin.natAdd n
        (⟨i.val - n, by omega⟩ : Fin 2) := by
      apply Fin.ext
      simp
      omega
    rw [heq]
    exact Fin.append_right _ _ _
  funext i
  rw [ActualWordBoundary.turnRotateN_word,
    turnWord_iterate_apply (n + 1) 2 (by omega) word i]
  split_ifs with hi
  · have h : word ⟨n + 1 + 1 - 2 + i.val, by omega⟩ = true :=
      hright _ (by change n ≤ n + 1 + 1 - 2 + i.val; omega)
    simp only [h, Bool.not_true]
  · apply hleft
    change i.val - 2 < n
    omega

private theorem allRight_rotateN (n steps : ℕ) :
    rotateBoundaryWordN steps (fun _ : Fin (n + 2) => false) =
      (fun _ => false) := by
  induction steps with
  | zero => rfl
  | succ steps ih =>
      rw [rotateBoundaryWordN_succ]
      have hrotate :
          rotateBoundaryColour (fun _ : Fin (n + 2) => false) =
            (fun _ => false) := by
        funext i
        rfl
      rw [hrotate, ih]

theorem mixedPair_return_word (n : ℕ)
    (caps : ActualEqualityCaps palette)
    (mixed : PaletteFormalBoundary palette
      (Fin.append (fun _ : Fin n => false)
        (fun _ : Fin 2 => true))) :
    rotateBoundaryWordN n
      ((⟨_, mixed⟩ : ActualWordBoundary palette (n + 2)).turnRotateN
        caps 2).word = (fun _ => false) := by
  rw [mixedPair_turnTwo_word n caps mixed]
  exact allRight_rotateN n n

/-- Two actual unit equality collars transfer the two exposed left
ports rightward; an ordinary physical rotation restores their order
after the untouched right prefix. -/
noncomputable def caiFuActualMixedPairReturnRight (n : ℕ)
    (caps : ActualEqualityCaps palette)
    (mixed : PaletteFormalBoundary palette
      (Fin.append (fun _ : Fin n => false)
        (fun _ : Fin 2 => true))) :
    PaletteFormalBoundary palette
      (fun _ : Fin (n + 2) => false) :=
  (((⟨_, mixed⟩ : ActualWordBoundary palette (n + 2)).turnRotateN
    caps 2).diagram.rotateN n).relabelColour
      (mixedPair_return_word n caps mixed)

/-- Shore transfer and order restoration preserve every tensor
coefficient exactly, including zero coefficients. -/
theorem caiFuActualMixedPairReturnRight_value (n : ℕ)
    (caps : ActualEqualityCaps palette)
    (mixed : PaletteFormalBoundary palette
      (Fin.append (fun _ : Fin n => false)
        (fun _ : Fin 2 => true))) :
    (caiFuActualMixedPairReturnRight n caps mixed).sourceValue =
      mixed.sourceValue := by
  unfold caiFuActualMixedPairReturnRight
  rw [PaletteFormalBoundary.sourceValue_relabelColour,
    PaletteFormalBoundary.sourceValue_rotateN_linear_iterate,
    ActualWordBoundary.sourceValue_turnRotateN]
  rw [← Function.iterate_add_apply]
  simpa [Nat.add_comm] using
    (rotateBoundaryTensor_iterate_width (F := K) (d := 2)
      (n + 2) mixed.sourceValue)

/-- The physical D-squared adjacent join has an all-right
boundary with the original ordered pair-flip table. -/
theorem caiFuActualDSquaredAdjacentLast_right_table
    (n : ℕ) (hn : 0 < n)
    (caps : ActualEqualityCaps palette)
    (source : PaletteFormalBoundary palette
      (fun _ : Fin (n + 2) => false))
    (block : PaletteFormalBoundary palette
      (fun _ : Fin 4 => true))
    (scalar : K)
    (hblock : ∀ v u x y : Fin 2,
      (block.rotate).sourceValue ![v,u,x,y] =
        scalar * (if u ≠ x then 1 else 0) *
          (if y ≠ v then 1 else 0))
    (head : Fin n → Fin 2) (x y : Fin 2) :
    (caiFuActualMixedPairReturnRight n caps
      (caiFuActualDSquaredAdjacentLast n hn source block)).sourceValue
        (Fin.append head ![x,y]) =
      scalar * source.sourceValue
        (Fin.append head ![caiFuPairFlipBit x,
          caiFuPairFlipBit y]) := by
  rw [caiFuActualMixedPairReturnRight_value]
  exact caiFuActualDSquaredAdjacentLast_table n hn source block
    scalar hblock head x y

end SymPlGH.Bridge

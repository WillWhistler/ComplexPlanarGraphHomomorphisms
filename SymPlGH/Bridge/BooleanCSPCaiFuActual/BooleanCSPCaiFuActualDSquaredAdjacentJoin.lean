module

public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualDSquaredAdjacentTensor
public import SymPlGH.Bridge.Palette.PaletteLastFirstJoinValue
public import SymPlGH.Bridge.Palette.PaletteMixedBoundarySwapLast

/-!
# Physical adjacent attachment of the D-squared block

The last two right ports of an ordered host are joined to the first
two ports of a turned, all-left four-port block. The two remaining
block ports are exposed in order on the left shore. Each join is an
adjacent planar closure. A nonempty untouched host prefix supplies
the predecessor corner for the second closure; the binary case has
the separate `caiFuActualBinaryPairFlip` construction.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Diagram
  SymPlGH.Core.CaiFu

variable {K : Type} [Field K] {palette : Palette K 2}

theorem falseWord_snoc (n : ℕ) :
    (fun _ : Fin (n+2) => false) =
      Fin.snoc (fun _ : Fin (n+1) => false) false := by
  funext i
  cases i using Fin.lastCases with
  | last => simp
  | cast old => simp

theorem trueWord_rotate_cons :
    rotateBoundaryColour (fun _ : Fin 4 => true) =
      Fin.cons true (fun _ : Fin 3 => true) := by
  funext i
  fin_cases i <;> rfl

/-- First literal adjacent closure: the host's last right port meets
the turned block's first left port. -/
def caiFuActualDSquaredFirstJoin
    (n : ℕ)
    (source : PaletteFormalBoundary palette
      (fun _ : Fin (n+2) => false))
    (block : PaletteFormalBoundary palette
      (fun _ : Fin 4 => true)) :
    PaletteFormalBoundary palette
      (Fin.append (fun _ : Fin (n+1) => false)
        (fun _ : Fin 3 => true)) :=
  lastFirstJoin (by omega : 0 < n+1) palette
    (fun _ : Fin (n+1) => false) (fun _ : Fin 3 => true)
    (source.relabelColour (falseWord_snoc n))
    ((block.rotate).relabelColour trueWord_rotate_cons)

theorem firstJoin_secondColour (n : ℕ) :
    let word := Fin.append (fun _ : Fin (n+1) => false)
      (fun _ : Fin 3 => true)
    let hc : (n+1)+3 = (n+2)+2 := by omega
    (word ∘ Fin.cast hc.symm) (middlePairFirst n 2) ≠
      (word ∘ Fin.cast hc.symm) (middlePairSecond n 2) := by
  dsimp only
  let hc : (n+1)+3 = (n+2)+2 := by omega
  have hfirst : Fin.cast hc.symm (middlePairFirst n 2) =
      Fin.castAdd 3 (⟨n, by omega⟩ : Fin (n+1)) := Fin.ext rfl
  have hsecond : Fin.cast hc.symm (middlePairSecond n 2) =
      Fin.natAdd (n+1) (0 : Fin 3) := Fin.ext rfl
  simp only [Function.comp_apply]
  rw [hfirst, hsecond]
  simp only [Fin.append_left, Fin.append_right]
  decide

/-- Both physical closures are planar. The output's first `n` ports
are old right ports and its final two ports are new left ports. -/
def caiFuActualDSquaredLastJoin
    (n : ℕ) (hn : 0 < n)
    (source : PaletteFormalBoundary palette
      (fun _ : Fin (n+2) => false))
    (block : PaletteFormalBoundary palette
      (fun _ : Fin 4 => true)) :
    PaletteFormalBoundary palette
      (PaletteFormalBoundary.deleteBoundaryWord
        ((Fin.append (fun _ : Fin (n+1) => false)
          (fun _ : Fin 3 => true)) ∘
          Fin.cast (show (n+1)+3 = (n+2)+2 by omega).symm)
        (middlePairFirst n 2) (middlePairSecond n 2)
        (middlePair_distinct n 2)) :=
  let stage := caiFuActualDSquaredFirstJoin n source block
  let hc : (n+1)+3 = (n+2)+2 := by omega
  let stage := stage.castPortCount hc
  stage.closeMiddleCanonical (a := n) (b := 2)
    hn (firstJoin_secondColour n)

theorem lastJoin_outputWord (n : ℕ) :
    PaletteFormalBoundary.deleteBoundaryWord
      ((Fin.append (fun _ : Fin (n+1) => false)
        (fun _ : Fin 3 => true)) ∘
        Fin.cast (show (n+1)+3 = (n+2)+2 by omega).symm)
      (middlePairFirst n 2) (middlePairSecond n 2)
      (middlePair_distinct n 2) =
    Fin.append (fun _ : Fin n => false)
      (fun _ : Fin 2 => true) := by
  funext i
  refine Fin.addCases (fun left => ?_) (fun right => ?_) i
  · rw [deleteBoundaryWord_middlePair]
    have hidx :
        Fin.cast (show (n+1)+3 = (n+2)+2 by omega).symm
          (middlePairExpanded n 2 (Fin.castAdd 2 left)) =
        Fin.castAdd 3 left.castSucc := by
      apply Fin.ext
      simp [middlePairExpanded, show left.val < n by omega]
    simp only [Function.comp_apply]
    rw [hidx, Fin.append_left, Fin.append_left]
  · rw [deleteBoundaryWord_middlePair]
    have hidx :
        Fin.cast (show (n+1)+3 = (n+2)+2 by omega).symm
          (middlePairExpanded n 2 (Fin.natAdd n right)) =
        Fin.natAdd (n+1) right.succ := by
      apply Fin.ext
      simp [middlePairExpanded, show ¬(n+right.val < n) by omega]
      omega
    simp only [Function.comp_apply]
    rw [hidx, Fin.append_right, Fin.append_right]

/-- A public typed boundary with the literal surviving port order:
old right prefix followed by two new left outputs. -/
def caiFuActualDSquaredAdjacentLast
    (n : ℕ) (hn : 0 < n)
    (source : PaletteFormalBoundary palette
      (fun _ : Fin (n+2) => false))
    (block : PaletteFormalBoundary palette
      (fun _ : Fin 4 => true)) :
    PaletteFormalBoundary palette
      (Fin.append (fun _ : Fin n => false)
        (fun _ : Fin 2 => true)) :=
  (caiFuActualDSquaredLastJoin n hn source block).relabelColour
    (lastJoin_outputWord n)

/-- The first physical join sums the host's final port against the
first port of the turned D-squared block. -/
theorem caiFuActualDSquaredFirstJoin_value
    (n : ℕ)
    (source : PaletteFormalBoundary palette
      (fun _ : Fin (n+2) => false))
    (block : PaletteFormalBoundary palette
      (fun _ : Fin 4 => true))
    (head : Fin (n+1) → Fin 2) (tail : Fin 3 → Fin 2) :
    (caiFuActualDSquaredFirstJoin n source block).sourceValue
        (Fin.append head tail) =
      ∑ v : Fin 2,
        source.sourceValue (Fin.snoc head v) *
          (block.rotate).sourceValue (Fin.cons v tail) := by
  unfold caiFuActualDSquaredFirstJoin
  rw [lastFirstJoin_value]
  simp only [PaletteFormalBoundary.sourceValue_relabelColour]

/-- The value of the adjacent join at the last position is the source contracted with the rotated
    block on the joined pair. -/
theorem caiFuActualDSquaredAdjacentLast_value
    (n : ℕ) (hn : 0 < n)
    (source : PaletteFormalBoundary palette
      (fun _ : Fin (n+2) => false))
    (block : PaletteFormalBoundary palette
      (fun _ : Fin 4 => true))
    (head : Fin n → Fin 2) (x y : Fin 2) :
    (caiFuActualDSquaredAdjacentLast n hn source block).sourceValue
        (Fin.append head ![x,y]) =
      ∑ u : Fin 2, ∑ v : Fin 2,
        source.sourceValue (Fin.append head ![u,v]) *
          (block.rotate).sourceValue ![v,u,x,y] := by
  unfold caiFuActualDSquaredAdjacentLast
  rw [PaletteFormalBoundary.sourceValue_relabelColour]
  unfold caiFuActualDSquaredLastJoin
  dsimp only
  unfold PaletteFormalBoundary.closeMiddleCanonical
  rw [PaletteFormalBoundary.sourceValue_closeAdjacentCanonical]
  unfold SymPlGH.Diagram.HalfEdge.contractBoundaryPair
  simp only [PaletteFormalBoundary.sourceValue_castPortCount]
  have hassign (u : Fin 2) :
      SymPlGH.Diagram.HalfEdge.extendBoundaryAssignment
        (middlePairFirst n 2) (middlePairSecond n 2)
        (Fin.append head ![x,y] ∘
          SymPlGH.Encoding.FinRemoval.removeTwoEquivOfDistinct
            (middlePairFirst n 2) (middlePairSecond n 2)
            (middlePair_distinct n 2)) u ∘
        Fin.cast (show (n+1)+3 = (n+2)+2 by omega) =
      Fin.append (Fin.snoc head u) (Fin.cons u ![x,y]) := by
    simpa [Function.comp_def, Fin.cast] using
      (lastFirstJoin_extendedAssignment n 2 head ![x,y] u)
  simp_rw [hassign]
  simp_rw [caiFuActualDSquaredFirstJoin_value]
  have hsource (u v : Fin 2) :
      Fin.snoc (Fin.snoc head u) v =
        Fin.append head ![u,v] := by
    have hpair : ![u,v] = Fin.snoc ![u] v := by
      funext i
      fin_cases i <;> rfl
    rw [hpair, Fin.append_snoc]
    congr 1
    exact Fin.snoc_eq_append head u
  have hblock (u v : Fin 2) :
      Fin.cons v (Fin.cons u ![x,y]) = ![v,u,x,y] := by
    funext i
    fin_cases i <;> rfl
  simp_rw [hsource, hblock]

/-- The actual planar attachment flips the final adjacent pair,
preserves every earlier ordered host port, and charges exactly one
copy of the D-squared scalar. -/
theorem caiFuActualDSquaredAdjacentLast_table
    (n : ℕ) (hn : 0 < n)
    (source : PaletteFormalBoundary palette
      (fun _ : Fin (n+2) => false))
    (block : PaletteFormalBoundary palette
      (fun _ : Fin 4 => true))
    (scalar : K)
    (hblock : ∀ v u x y : Fin 2,
      (block.rotate).sourceValue ![v,u,x,y] =
        scalar * (if u ≠ x then 1 else 0) *
          (if y ≠ v then 1 else 0))
    (head : Fin n → Fin 2) (x y : Fin 2) :
    (caiFuActualDSquaredAdjacentLast n hn source block).sourceValue
        (Fin.append head ![x,y]) =
      scalar * source.sourceValue
        (Fin.append head ![caiFuPairFlipBit x,
          caiFuPairFlipBit y]) := by
  rw [caiFuActualDSquaredAdjacentLast_value]
  exact caiFuDSquared_adjacentLastTensor n source block scalar
    hblock head x y

end SymPlGH.Bridge

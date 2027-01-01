module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuMiddleStarAnchorSplit
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuBinaryCoreSubstitution
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuBinaryCoreProbeMenu
/-!
# The compatible binary core from an arbitrary actual right source

The compatible collar uses only the source's planar boundary and
ordered table.  The source may itself be a gadget produced during an
earlier reduction; it need not be a named palette corolla.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open scoped Classical BigOperators

/-- Reassociating the physical port count transports any actual
first-then-tail right source to the middle-star source order. -/
theorem middleStarSplit_standardSource_of_mem
    (P : Presentation 2)
    {n : ℕ} (selected : Fin n)
    (original : Fin 2 → (Fin n → Fin 2) → P.K)
    (hsource :
      (fun bits : Fin (n + 1) → Fin 2 =>
        original (bits 0) (fun tail => bits tail.succ)) ∈
      actualBoundaryValues P.palette (n + 1)
        (fun _ => false)) :
    middleStarStandardSource selected.val
        (middleStarSplitAfter selected)
        (middleStarSplitOriginal selected original) ∈
      actualBoundaryValues P.palette
        ((selected.val + 2) + middleStarSplitAfter selected)
        (fun _ => false) := by
  let count : n + 1 =
      (selected.val + 2) + middleStarSplitAfter selected :=
    (middleStarSplit_fullCount selected).symm
  have hcast :
      (castBoundaryTensor count)
        (fun bits : Fin (n + 1) → Fin 2 =>
          original (bits 0) (fun tail => bits tail.succ)) ∈
      actualBoundaryValues P.palette
        ((selected.val + 2) + middleStarSplitAfter selected)
        (fun _ => false) := by
    have himage := Set.mem_image_of_mem
      (castBoundaryTensor count) hsource
    simpa [actualBoundaryValues_cast] using himage
  have hvalue :
      (castBoundaryTensor count)
        (fun bits : Fin (n + 1) → Fin 2 =>
          original (bits 0) (fun tail => bits tail.succ)) =
        middleStarStandardSource selected.val
          (middleStarSplitAfter selected)
          (middleStarSplitOriginal selected original) := by
    funext modelBits
    rw [castBoundaryTensor_apply]
    let oldBits : Fin (n + 1) → Fin 2 :=
      modelBits ∘ Fin.cast count
    have hmodel : oldBits ∘
        middleStarSplitFullEquiv selected = modelBits := by
      funext port
      apply congrArg modelBits
      apply Fin.ext
      rfl
    have hread := middleStarSplit_standardSource
      selected original oldBits
    rw [hmodel] at hread
    exact hread.symm
  rw [hvalue] at hcast
  exact hcast

/-- Opposite-shore unary probes realize the compatible binary core
from any actual right boundary with the original ordered table. -/
theorem caiFuPhysicalBinaryCore_arbitraryAnchorScaledActual_of_mem
    (P : Presentation 2)
    {n : ℕ}
    (partition : Setoid (Fin n))
    (original : Fin 2 → (Fin n → Fin 2) → P.K)
    (retained : Quotient partition)
    (anchor : (block : Quotient partition) →
      caiFuPartitionPorts partition block)
    (initial final : Quotient partition → P.K)
    (selected : Fin n)
    (hselected : selected = (anchor retained).val)
    (hsource :
      (fun bits : Fin (n + 1) → Fin 2 =>
        original (bits 0) (fun tail => bits tail.succ)) ∈
      actualBoundaryValues P.palette (n + 1)
        (fun _ => false))
    (beforeProbe : Fin selected.val → Fin 2 → P.K)
    (afterProbe : Fin (middleStarSplitAfter selected) →
      Fin 2 → P.K)
    (beforeScalar : Fin selected.val → P.K)
    (afterScalar : Fin (middleStarSplitAfter selected) → P.K)
    (hbefore : ∀ j : Fin selected.val,
      unaryBoundaryValue (beforeProbe j) ∈
        actualBoundaryValues P.palette 1 ![true])
    (hafter : ∀ j : Fin (middleStarSplitAfter selected),
      unaryBoundaryValue (afterProbe j) ∈
        actualBoundaryValues P.palette 1 ![true])
    (hbeforeTable : ∀ j state,
      beforeProbe j state = beforeScalar j *
        middleStarBeforeProbe selected.val
          (middleStarSplitAfter selected)
          (middleStarSplitWeight selected
            (caiFuPhysicalUnaryWeight partition retained
              anchor initial final)) j state)
    (hafterTable : ∀ j state,
      afterProbe j state = afterScalar j *
        middleStarAfterProbe selected.val
          (middleStarSplitAfter selected)
          (middleStarSplitWeight selected
            (caiFuPhysicalUnaryWeight partition retained
              anchor initial final)) j state) :
    (fun boundary : Fin 2 → Fin 2 =>
      ((∏ j : Fin selected.val, beforeScalar j) *
        (∏ j : Fin (middleStarSplitAfter selected),
          afterScalar j)) *
        caiFuPhysicalBinaryCore partition original retained
          anchor initial final (boundary 0) (boundary 1)) ∈
      actualBoundaryValues P.palette 2
        (fun _ => false) := by
  have hsplit := middleStarSplit_standardSource_of_mem
    P selected original hsource
  have hbefore' (j : Fin selected.val) :
      unaryBoundaryValue (beforeProbe j) ∈
        actualBoundaryValues P.palette 1
          ![!(fun _ : Fin ((selected.val + 2) +
            middleStarSplitAfter selected) => false)
              (middleStarBefore selected.val
                (middleStarSplitAfter selected) j)] := by
    simpa using hbefore j
  have hafter' (j : Fin (middleStarSplitAfter selected)) :
      unaryBoundaryValue (afterProbe j) ∈
        actualBoundaryValues P.palette 1
          ![!(fun _ : Fin ((selected.val + 2) +
            middleStarSplitAfter selected) => false)
              (retainedSuffixPort
                (selected.val + 2)
                (middleStarSplitAfter selected) j)] := by
    simpa using hafter j
  have hactual := caiFuPhysicalBinaryCore_arbitraryAnchorScaledActual
    P partition original retained anchor initial final
    selected hselected (fun _ => false)
    beforeProbe afterProbe beforeScalar afterScalar
    hsplit hbefore' hafter' hbeforeTable hafterTable
  have hword : middleStarWord selected.val
      (middleStarSplitAfter selected) (fun _ => false) =
      (fun _ : Fin 2 => false) := by
    funext j
    simp [middleStarWord]
  simpa only [hword] using hactual

/-- A projective unary probe at each tail port realizes a nonzero
multiple of the compatible binary core from any actual right source. -/
theorem caiFuPhysicalBinaryCore_actual_of_globalProbes_of_mem
    (P : Presentation 2)
    {n : ℕ}
    (partition : Setoid (Fin n))
    (original : Fin 2 → (Fin n → Fin 2) → P.K)
    (retained : Quotient partition)
    (anchor : (block : Quotient partition) →
      caiFuPartitionPorts partition block)
    (initial final : Quotient partition → P.K)
    (hsource :
      (fun bits : Fin (n + 1) → Fin 2 =>
        original (bits 0) (fun tail => bits tail.succ)) ∈
      actualBoundaryValues P.palette (n + 1)
        (fun _ => false))
    (probe : Fin n → Fin 2 → P.K)
    (scalar : Fin n → P.K)
    (hprobe : ∀ port,
      unaryBoundaryValue (probe port) ∈
        actualBoundaryValues P.palette 1 ![true])
    (hscalar : ∀ port, scalar port ≠ 0)
    (htable : ∀ port state,
      probe port state = scalar port *
        (if state = 0 then 1 else
          caiFuPhysicalUnaryWeight partition retained
            anchor initial final port)) :
    ∃ scale : P.K,
      scale ≠ 0 ∧
      (fun boundary : Fin 2 → Fin 2 =>
        scale * caiFuPhysicalBinaryCore partition original
          retained anchor initial final
            (boundary 0) (boundary 1)) ∈
        actualBoundaryValues P.palette 2
          (fun _ => false) := by
  let selected := (anchor retained).val
  let after := middleStarSplitAfter selected
  let tailEquiv := middleStarSplitTailEquiv selected
  let beforeProbe : Fin selected.val → Fin 2 → P.K :=
    fun j => probe (tailEquiv
      (middleStarTailBefore selected.val after j))
  let afterProbe : Fin after → Fin 2 → P.K :=
    fun j => probe (tailEquiv
      (middleStarTailAfter selected.val after j))
  let beforeScalar : Fin selected.val → P.K :=
    fun j => scalar (tailEquiv
      (middleStarTailBefore selected.val after j))
  let afterScalar : Fin after → P.K :=
    fun j => scalar (tailEquiv
      (middleStarTailAfter selected.val after j))
  let scale :=
    (∏ j : Fin selected.val, beforeScalar j) *
      (∏ j : Fin after, afterScalar j)
  refine ⟨scale, ?_, ?_⟩
  · exact caiFuMiddleStarScalarProduct_ne_zero
      selected.val after beforeScalar afterScalar
      (by intro j; exact hscalar _)
      (by intro j; exact hscalar _)
  · have hbefore (j : Fin selected.val) :
        unaryBoundaryValue (beforeProbe j) ∈
          actualBoundaryValues P.palette 1 ![true] :=
      hprobe _
    have hafter (j : Fin after) :
        unaryBoundaryValue (afterProbe j) ∈
          actualBoundaryValues P.palette 1 ![true] :=
      hprobe _
    have hbeforeTable (j : Fin selected.val)
        (state : Fin 2) :
        beforeProbe j state = beforeScalar j *
          middleStarBeforeProbe selected.val after
            (middleStarSplitWeight selected
              (caiFuPhysicalUnaryWeight partition retained
                anchor initial final)) j state := by
      exact htable _ state
    have hafterTable (j : Fin after)
        (state : Fin 2) :
        afterProbe j state = afterScalar j *
          middleStarAfterProbe selected.val after
            (middleStarSplitWeight selected
              (caiFuPhysicalUnaryWeight partition retained
                anchor initial final)) j state := by
      exact htable _ state
    exact caiFuPhysicalBinaryCore_arbitraryAnchorScaledActual_of_mem
      P partition original retained anchor initial final
      selected rfl hsource
      beforeProbe afterProbe beforeScalar afterScalar
      hbefore hafter hbeforeTable hafterTable

/-- The four-weight menu closes the compatible binary core from any
actual right source, including a previously constructed planar row. -/
theorem caiFuPhysicalBinaryCore_actual_of_menu_of_mem
    (P : Presentation 2)
    {n : ℕ}
    (partition : Setoid (Fin n))
    (original : Fin 2 → (Fin n → Fin 2) → P.K)
    (retained : Quotient partition)
    (anchor : (block : Quotient partition) →
      caiFuPartitionPorts partition block)
    (initial final : Quotient partition → P.K)
    (a b c : P.K)
    (hweights : ∀ block,
      (initial block = a ∨ initial block = b ∨
        initial block = c) ∧
      initial block ≠ 0 ∧
      (final block = a ∨ final block = b ∨
        final block = c))
    (hmenu : ∀ w : P.K,
      w = 1 ∨ w = a ∨ w = b ∨ w = c →
      ∃ (probe : Fin 2 → P.K) (scalar : P.K),
        unaryBoundaryValue probe ∈
          actualBoundaryValues P.palette 1 ![true] ∧
        scalar ≠ 0 ∧
        ∀ state : Fin 2,
          probe state = scalar *
            (if state = 0 then 1 else w))
    (hsource :
      (fun bits : Fin (n + 1) → Fin 2 =>
        original (bits 0) (fun tail => bits tail.succ)) ∈
      actualBoundaryValues P.palette (n + 1)
        (fun _ => false)) :
    ∃ scale : P.K,
      scale ≠ 0 ∧
      (fun boundary : Fin 2 → Fin 2 =>
        scale * caiFuPhysicalBinaryCore partition original
          retained anchor initial final
            (boundary 0) (boundary 1)) ∈
        actualBoundaryValues P.palette 2
          (fun _ => false) := by
  obtain ⟨probe, scalar, hprobe, hscalar, htable⟩ :=
    caiFuPhysicalUnaryProbes_of_menu partition retained
      anchor initial final a b c hweights
      (fun unary =>
        unaryBoundaryValue unary ∈
          actualBoundaryValues P.palette 1 ![true])
      hmenu
  exact caiFuPhysicalBinaryCore_actual_of_globalProbes_of_mem
    P partition original retained anchor initial final
    hsource probe scalar hprobe hscalar htable

end SymPlGH.Bridge

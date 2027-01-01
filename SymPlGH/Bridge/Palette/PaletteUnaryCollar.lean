module

public import SymPlGH.Bridge.Palette.PaletteProjectiveFrame
public import SymPlGH.Diagram.OrderedGadgetBinary

/-!
# A planar unary collar at the last boundary port

An actual one-port gadget of the opposite boundary colour can be
juxtaposed with an actual open gadget and glued to its last port. The
remaining ordered boundary is the original initial segment. The
construction uses only a genuine palette certificate for each input.
-/

@[expose] public section

namespace SymPlGH.Diagram.OrderedGadget

open SymPlGH.Encoding.FinRemoval

variable {F : Type} {d : ℕ}

/-- Last host port in the concatenation with a one-port probe. -/
def unaryCollarFirst (n : ℕ) : Fin (n + 1 + 1) :=
  Fin.castAdd 1 (Fin.last n)

/-- The sole probe port in the concatenation. -/
def unaryCollarSecond (n : ℕ) : Fin (n + 1 + 1) :=
  Fin.natAdd (n + 1) 0

/-- The two collar ports differ. -/
theorem unaryCollarFirst_ne_second (n : ℕ) :
    unaryCollarFirst n ≠ unaryCollarSecond n := by
  intro h
  have hv := congrArg Fin.val h
  dsimp [unaryCollarFirst, unaryCollarSecond] at hv
  omega

/-- Compression after deleting the final two ports leaves each
surviving initial port at the same numeric position. -/
theorem unaryCollar_survivor_val (n : ℕ) (k : Fin n) :
    (((removeTwoEquivOfDistinct
      (unaryCollarFirst n) (unaryCollarSecond n)
      (unaryCollarFirst_ne_second n)).symm k).val).val =
        k.val := by
  let removal := removeTwoEquivOfDistinct
    (unaryCollarFirst n) (unaryCollarSecond n)
    (unaryCollarFirst_ne_second n)
  have hbound (i : Fin n) : ((removal.symm i).val).val < n := by
    have hfirst : ((removal.symm i).val).val ≠ n := by
      intro h
      exact (removal.symm i).property.1
        (Fin.ext (by simpa [unaryCollarFirst] using h))
    have hsecond : ((removal.symm i).val).val ≠ n + 1 := by
      intro h
      exact (removal.symm i).property.2
        (Fin.ext (by simpa [unaryCollarSecond] using h))
    have hlt := (removal.symm i).val.isLt
    omega
  let compressed : Fin n → Fin n :=
    fun i => ⟨((removal.symm i).val).val, hbound i⟩
  have hstrict : StrictMono compressed := by
    intro a b hab
    exact (removeTwoEquivOfDistinct_symm_strictMono
      (unaryCollarFirst n) (unaryCollarSecond n)
      (unaryCollarFirst_ne_second n)) hab
  have hsurj : Function.Surjective compressed :=
    Finite.injective_iff_surjective.mp hstrict.injective
  let iso : Fin n ≃o Fin n :=
    StrictMono.orderIsoOfSurjective compressed hstrict hsurj
  have hk := Fin.coe_orderIso_apply iso k
  simpa [iso, compressed] using hk

/-- The same order argument for a shape whose boundary count is known
only through a proof, as happens after typed-to-code conversion. -/
private theorem remove_final_two_survivor_val
    {size : ℕ} (first second : Fin size)
    (hd : first ≠ second)
    (hfirst : first.val = size - 2)
    (hsecond : second.val = size - 1)
    (k : Fin (size - 2)) :
    (((removeTwoEquivOfDistinct first second hd).symm k).val).val =
      k.val := by
  let removal := removeTwoEquivOfDistinct first second hd
  have hsize : 2 ≤ size :=
    two_le_of_distinct first second hd
  have hbound (i : Fin (size - 2)) :
      ((removal.symm i).val).val < size - 2 := by
    have ha : ((removal.symm i).val).val ≠ size - 2 := by
      intro h
      exact (removal.symm i).property.1
        (Fin.ext (h.trans hfirst.symm))
    have hb : ((removal.symm i).val).val ≠ size - 1 := by
      intro h
      exact (removal.symm i).property.2
        (Fin.ext (h.trans hsecond.symm))
    have hlt := (removal.symm i).val.isLt
    omega
  let compressed : Fin (size - 2) → Fin (size - 2) :=
    fun i => ⟨((removal.symm i).val).val, hbound i⟩
  have hstrict : StrictMono compressed := by
    intro a b hab
    exact (removeTwoEquivOfDistinct_symm_strictMono
      first second hd) hab
  have hsurj : Function.Surjective compressed :=
    Finite.injective_iff_surjective.mp hstrict.injective
  let iso : Fin (size - 2) ≃o Fin (size - 2) :=
    StrictMono.orderIsoOfSurjective compressed hstrict hsurj
  have hk := Fin.coe_orderIso_apply iso k
  simpa [iso, compressed] using hk

private theorem unaryCollar_survivor_compress (n : ℕ)
    (k : Fin n) :
    let removal := removeTwoEquivOfDistinct
      (unaryCollarFirst n) (unaryCollarSecond n)
      (unaryCollarFirst_ne_second n)
    removal ⟨Fin.castAdd 2 k, by
      constructor <;> intro h
      all_goals
        have hv := congrArg Fin.val h
        dsimp [unaryCollarFirst, unaryCollarSecond] at hv
        omega⟩ = k := by
  intro removal
  have hsymm : removal.symm k =
      ⟨Fin.castAdd 2 k, by
        constructor <;> intro h
        all_goals
          have hv := congrArg Fin.val h
          dsimp [unaryCollarFirst, unaryCollarSecond] at hv
          omega⟩ := by
    apply Subtype.ext
    apply Fin.ext
    exact unaryCollar_survivor_val n k
  rw [← hsymm]
  exact removal.apply_symm_apply k

/-- Extending the surviving boundary assignment at the final two ports
is exactly two successive snocs with the common contracted value. -/
theorem unaryCollar_extendedAssignment
    (n : ℕ) (a : Fin n → Domain d)
    (x : Domain d) :
    HalfEdge.extendBoundaryAssignment
      (unaryCollarFirst n) (unaryCollarSecond n)
      (a ∘ removeTwoEquivOfDistinct
        (unaryCollarFirst n) (unaryCollarSecond n)
        (unaryCollarFirst_ne_second n))
      x =
        Fin.snoc (Fin.snoc a x) x := by
  funext j
  cases j using Fin.lastCases with
  | last =>
      have hlast : (Fin.last (n + 1) : Fin (n + 1 + 1)) =
          unaryCollarSecond n := by
        apply Fin.ext
        rfl
      rw [hlast]
      simp
      rw [← hlast]
      simp
  | cast j =>
      cases j using Fin.lastCases with
      | last =>
          have hlast :
              (Fin.castSucc (Fin.last n) :
                Fin (n + 1 + 1)) =
                  unaryCollarFirst n := by
            apply Fin.ext
            rfl
          rw [hlast]
          simp
          rw [← hlast]
          simp
      | cast k =>
          let survivor :
              HalfEdge.SurvivingBoundary (Fin (n + 1 + 1))
                (unaryCollarFirst n) (unaryCollarSecond n) :=
            ⟨Fin.castSucc (Fin.castSucc k), by
              constructor <;> intro h
              all_goals
                have hv := congrArg Fin.val h
                dsimp [unaryCollarFirst,
                  unaryCollarSecond] at hv
                omega⟩
          have hsurvivor :
              HalfEdge.extendBoundaryAssignment
                (unaryCollarFirst n) (unaryCollarSecond n)
                (a ∘ removeTwoEquivOfDistinct
                  (unaryCollarFirst n) (unaryCollarSecond n)
                  (unaryCollarFirst_ne_second n))
                x survivor.val =
                  a ((removeTwoEquivOfDistinct
                    (unaryCollarFirst n) (unaryCollarSecond n)
                    (unaryCollarFirst_ne_second n)) survivor) :=
            HalfEdge.extendBoundaryAssignment_surviving
              (unaryCollarFirst n) (unaryCollarSecond n)
              (a ∘ removeTwoEquivOfDistinct
                (unaryCollarFirst n) (unaryCollarSecond n)
                (unaryCollarFirst_ne_second n)) x survivor
          have hindex : (removeTwoEquivOfDistinct
              (unaryCollarFirst n) (unaryCollarSecond n)
              (unaryCollarFirst_ne_second n)) survivor = k := by
            let removal := removeTwoEquivOfDistinct
              (unaryCollarFirst n) (unaryCollarSecond n)
              (unaryCollarFirst_ne_second n)
            have hsymm : removal.symm k = survivor := by
              apply Subtype.ext
              apply Fin.ext
              simpa [survivor] using
                unaryCollar_survivor_val n k
            rw [← hsymm]
            exact removal.apply_symm_apply k
          simpa [survivor, hindex] using hsurvivor

/-- Glue a one-port probe to the last port of a host, retaining the
host's preceding ports in their original order. -/
def unaryCollarLast {n : ℕ}
    (host : OrderedGadget F d (n + 1))
    (probe : OrderedGadget F d 1) :
    OrderedGadget F d n :=
  ((host.juxtapose probe).closePair
    (unaryCollarFirst n) (unaryCollarSecond n)
    (unaryCollarFirst_ne_second n)).castPortCount (by omega)

/-- Exact contraction law for the last-port collar, with no projective
scalar: the remaining boundary order is the host's first `n` ports. -/
theorem evaluate_unaryCollarLast
    [Field F] {n : ℕ} (host : OrderedGadget F d (n + 1))
    (probe : OrderedGadget F d 1)
    (a : Fin n → Domain d) :
    (host.unaryCollarLast probe).evaluate a =
      ∑ x : Domain d,
        host.evaluate (Fin.snoc a x) *
          probe.evaluate ![x] := by
  unfold unaryCollarLast
  rw [evaluate_castPortCount, evaluate_closePair]
  unfold HalfEdge.contractBoundaryPair
  apply Finset.sum_congr rfl
  intro x _
  rw [evaluate_juxtapose]
  have hcast :
      (a ∘ Fin.cast (by omega :
        n + 1 + 1 - 2 = n)) = a := by
    funext j
    rfl
  rw [hcast, unaryCollar_extendedAssignment]
  congr 1
  · congr 1
    funext j
    have hcastSucc : (Fin.castAdd 1 j : Fin (n + 1 + 1)) =
        j.castSucc := Fin.ext rfl
    simp only [Function.comp_apply, hcastSucc,
      Fin.snoc_castSucc]
  · congr 1
    funext j
    have hj : j = (0 : Fin 1) := Subsingleton.elim j 0
    subst j
    have hlast : Fin.natAdd (n + 1) (0 : Fin 1) =
        Fin.last (n + 1) := Fin.ext rfl
    simp only [Function.comp_apply, hlast, Fin.snoc_last]
    simp

/-- The collar is componentwise outer-plane. -/
theorem unaryCollarLast_isComponentwiseOuterPlane
    {n : ℕ} (host : OrderedGadget F d (n + 1))
    (probe : OrderedGadget F d 1)
    (hhost : host.IsComponentwiseOuterPlane)
    (hprobe : probe.IsComponentwiseOuterPlane) :
    (host.unaryCollarLast probe).IsComponentwiseOuterPlane := by
  unfold unaryCollarLast
  apply castPortCount_isComponentwiseOuterPlane
  have hplanar :
      (host.juxtapose probe).IsComponentwiseOuterPlane :=
    juxtapose_isComponentwiseOuterPlane host probe hhost hprobe
  cases n with
  | zero =>
      change ((host.juxtapose probe).closePair
        0 1 (by decide)).IsComponentwiseOuterPlane
      exact closePair_binary_isComponentwiseOuterPlane
        (host.juxtapose probe) hplanar
  | succ n =>
      let first : Fin (n + 1 + 1 + 1) :=
        unaryCollarFirst (n + 1)
      let second : Fin (n + 1 + 1 + 1) :=
        unaryCollarSecond (n + 1)
      let third : Fin (n + 1 + 1 + 1) :=
        ⟨n, by omega⟩
      have hthirdFirst : third ≠ first := by
        intro h
        have hv := congrArg Fin.val h
        dsimp [third, first, unaryCollarFirst] at hv
        omega
      have hthirdSecond : third ≠ second := by
        intro h
        have hv := congrArg Fin.val h
        dsimp [third, second, unaryCollarSecond] at hv
        omega
      have hfirstNonzero : first ≠ 0 := by
        intro h
        have hv := congrArg Fin.val h
        dsimp [first, unaryCollarFirst] at hv
        omega
      have hsecondNonzero : second ≠ 0 := by
        intro h
        have hv := congrArg Fin.val h
        dsimp [second, unaryCollarSecond] at hv
        omega
      have hfirstPred :
          (finRotate (n + 1 + 1 + 1)).symm first = third := by
        apply Fin.ext
        rw [coe_finRotate_symm_of_ne_zero hfirstNonzero]
        dsimp [first, third, unaryCollarFirst]
      have hsecondPred :
          (finRotate (n + 1 + 1 + 1)).symm second = first := by
        apply Fin.ext
        rw [coe_finRotate_symm_of_ne_zero hsecondNonzero]
        dsimp [first, second, unaryCollarFirst,
          unaryCollarSecond]
      exact (host.juxtapose probe).closePair_adjacent_isComponentwiseOuterPlane
        first second third
        (unaryCollarFirst_ne_second (n + 1))
        hthirdFirst hthirdSecond hfirstPred hsecondPred hplanar

end SymPlGH.Diagram.OrderedGadget

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget
open SymPlGH.Encoding.FinRemoval

variable {F : Type} [Field F] {d n : ℕ}
variable {palette : Palette F d}
variable {host : OrderedGadget F d (n + 1)}
variable {probe : OrderedGadget F d 1}

/-- The palette certificate of an actual one-port collar. -/
def PaletteFlagGadget.unaryCollarLast
    (hostCert : PaletteFlagGadget palette host)
    (probeCert : PaletteFlagGadget palette probe)
    (hopposite :
      hostCert.typedColour (Fin.last n) ≠
        probeCert.typedColour 0) :
    PaletteFlagGadget palette
      (host.unaryCollarLast probe) := by
  have hcolour :
      (hostCert.juxtapose probeCert).typedColour
          (unaryCollarFirst n) ≠
        (hostCert.juxtapose probeCert).typedColour
          (unaryCollarSecond n) := by
    rw [PaletteFlagGadget.typedColour_juxtapose]
    simpa [unaryCollarFirst, unaryCollarSecond,
      Fin.append] using hopposite
  exact ((hostCert.juxtapose probeCert).closePair
    (unaryCollarFirst n) (unaryCollarSecond n)
    (unaryCollarFirst_ne_second n) hcolour).castPortCount
      (by omega)

/-- The collar leaves the host's initial ordered colour word intact. -/
theorem PaletteFlagGadget.typedColour_unaryCollarLast
    (hostCert : PaletteFlagGadget palette host)
    (probeCert : PaletteFlagGadget palette probe)
    (hopposite :
      hostCert.typedColour (Fin.last n) ≠
        probeCert.typedColour 0) :
    (hostCert.unaryCollarLast probeCert hopposite).typedColour =
      fun j => hostCert.typedColour j.castSucc := by
  funext j
  simp [PaletteFlagGadget.unaryCollarLast,
    PaletteFlagGadget.typedColour,
    PaletteFlagGadget.castPortCount,
    PaletteFlagGadget.closePair,
    PaletteFlagGadget.juxtapose]
  let combined := host.juxtapose probe
  let firstCode := combined.codePort (unaryCollarFirst n)
  let secondCode := combined.codePort (unaryCollarSecond n)
  let removal := removeTwoEquivOfDistinct firstCode secondCode
    (combined.codePort_ne (unaryCollarFirst_ne_second n))
  let k := (host.unaryCollarLast probe).codePort j
  have hfirst : firstCode.val =
      combined.shape.boundaryCount - 2 := by
    rw [PaletteFlagGadget.codePort_val]
    dsimp [firstCode, unaryCollarFirst]
    rw [combined.boundaryCount_eq]
    omega
  have hsecond : secondCode.val =
      combined.shape.boundaryCount - 1 := by
    rw [PaletteFlagGadget.codePort_val]
    dsimp [secondCode, unaryCollarSecond]
    rw [combined.boundaryCount_eq]
    omega
  have hval := remove_final_two_survivor_val
    firstCode secondCode
    (combined.codePort_ne (unaryCollarFirst_ne_second n))
    hfirst hsecond k
  have hindex : (removal.symm k).val =
      Fin.castAdd probe.shape.boundaryCount
        (host.codePort j.castSucc) := by
    apply Fin.ext
    calc
      ((removal.symm k).val).val = k.val := hval
      _ = j.val := PaletteFlagGadget.codePort_val j
      _ = (host.codePort j.castSucc).val := by
        exact (PaletteFlagGadget.codePort_val
          (gadget := host) j.castSucc).symm
      _ = (Fin.castAdd probe.shape.boundaryCount
          (host.codePort j.castSucc)).val := rfl
  change Fin.addCases hostCert.boundaryColour probeCert.boundaryColour
      (removal.symm k).val =
    hostCert.boundaryColour (host.codePort j.castSucc)
  rw [hindex]
  exact Fin.addCases_left _

/-- A genuine opposite-colour unary probe contracts the final port of
an actual planar tensor, preserving the ordered initial boundary word.
The formula fixes the scalar exactly, including the zero tensor. -/
theorem actualBoundaryValues_unaryCollarLast
    (palette : Palette F d) (colour : Fin n → Bool)
    (side : Bool)
    (hostValue : (Fin (n + 1) → Domain d) → F)
    (probeValue : (Fin 1 → Domain d) → F)
    (hhost : hostValue ∈ actualBoundaryValues palette (n + 1)
      (Fin.snoc colour side))
    (hprobe : probeValue ∈ actualBoundaryValues palette 1
      ![!side]) :
    (fun a => ∑ x : Domain d,
      hostValue (Fin.snoc a x) * probeValue ![x]) ∈
      actualBoundaryValues palette n colour := by
  obtain ⟨host, hhostPlane, ⟨hostCert, hhostColour⟩,
    rfl⟩ := (mem_actualBoundaryValues_iff
      palette (n + 1) (Fin.snoc colour side) hostValue).mp hhost
  obtain ⟨probe, hprobePlane, ⟨probeCert, hprobeColour⟩,
    rfl⟩ := (mem_actualBoundaryValues_iff
      palette 1 ![!side] probeValue).mp hprobe
  have hopposite :
      hostCert.typedColour (Fin.last n) ≠
        probeCert.typedColour 0 := by
    rw [hhostColour, hprobeColour]
    simp
  apply (mem_actualBoundaryValues_iff palette n colour _).mpr
  refine ⟨host.unaryCollarLast probe,
    host.unaryCollarLast_isComponentwiseOuterPlane probe
      hhostPlane hprobePlane,
    ⟨hostCert.unaryCollarLast probeCert hopposite, ?_⟩, ?_⟩
  · rw [PaletteFlagGadget.typedColour_unaryCollarLast]
    funext j
    simp [hhostColour]
  · funext a
    exact evaluate_unaryCollarLast host probe a

/-- The same collar may start at any cyclic boundary cut. Rotating the
actual host selects the leg that becomes last; the surviving word keeps
the rotated cyclic order, so no crossing or arbitrary permutation is
used. -/
theorem actualBoundaryValues_rotatedUnaryCollar
    (palette : Palette F d) (word : Fin (n + 1) → Bool)
    (steps : ℕ)
    (hostValue : (Fin (n + 1) → Domain d) → F)
    (probeValue : (Fin 1 → Domain d) → F)
    (hhost : hostValue ∈
      actualBoundaryValues palette (n + 1) word)
    (hprobe : probeValue ∈ actualBoundaryValues palette 1
      ![!((rotateBoundaryColour^[steps]) word)
        (Fin.last n)]) :
    (fun a => ∑ x : Domain d,
      (((fun tensor =>
        rotateBoundaryTensorLinear (F := F) (d := d)
          (n + 1) tensor)^[steps]) hostValue)
        (Fin.snoc a x) * probeValue ![x]) ∈
      actualBoundaryValues palette n
        (fun j => ((rotateBoundaryColour^[steps]) word)
          j.castSucc) := by
  let rotatedWord := (rotateBoundaryColour^[steps]) word
  let rotatedValue :=
    ((fun tensor =>
      rotateBoundaryTensorLinear (F := F) (d := d)
        (n + 1) tensor)^[steps]) hostValue
  have hrotated : rotatedValue ∈
      actualBoundaryValues palette (n + 1)
        (Fin.snoc (fun j => rotatedWord j.castSucc)
          (rotatedWord (Fin.last n))) := by
    have hword : Fin.snoc (fun j => rotatedWord j.castSucc)
        (rotatedWord (Fin.last n)) = rotatedWord := by
      funext j
      cases j using Fin.lastCases <;> simp
    rw [hword]
    exact actualBoundaryValues_rotate_iterate_mem
      palette (n + 1) word hhost steps
  exact actualBoundaryValues_unaryCollarLast palette
    (fun j => rotatedWord j.castSucc)
    (rotatedWord (Fin.last n))
    rotatedValue probeValue hrotated hprobe

end SymPlGH.Bridge

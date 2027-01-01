module

public import SymPlGH.Bridge.Palette.PaletteFlagGadget

/-!
# Ordered boundary colours for palette operators

The input block has colour `false`; the output block has colour `true`.
This convention makes a palette left vertex a state and a palette right
vertex an effect. The final output block is reversed in the matrix reading.
-/

@[expose] public section

namespace SymPlGH.Bridge.PaletteFlagGadget

open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget
open SymPlGH.Encoding.FinRemoval
open SymPlGH.Encoding.IndexRemoval

variable {F : Type} [Field F] {d : ℕ} {palette : Palette F d}
variable {n : ℕ} {gadget : OrderedGadget F d n}

/-- The two colours as the two elements of the finite domain used by the
generic ordered-boundary permutation lemmas. -/
def colourFin : Bool → Fin 2
  | false => 0
  | true => 1

/-- The colour encoding is injective. -/
theorem colourFin_injective : Function.Injective colourFin := by
  intro first second h
  cases first <;> cases second <;> simp_all [colourFin]

/-- The boundary colours of a certified gadget, as elements of `Fin 2`. -/
def typedColourFin (cert : PaletteFlagGadget palette gadget) :
    Fin n → Fin 2 :=
  colourFin ∘ cert.typedColour

/-- Relabelling a certificate permutes its colours. -/
theorem typedColourFin_relabel
    (cert : PaletteFlagGadget palette gadget)
    (permutation : Equiv.Perm (Fin n)) :
    (cert.relabel permutation).typedColourFin =
      cert.typedColourFin ∘ permutation.symm := by
  funext port
  exact congrArg colourFin
    (congrFun (cert.typedColour_relabel permutation) port)

/-- A relabelled certificate has given colours exactly when the original has the permuted colours. -/
theorem typedColourFin_relabel_eq_iff
    (cert : PaletteFlagGadget palette gadget)
    (permutation : Equiv.Perm (Fin n))
    (target : Fin n → Fin 2) :
    (cert.relabel permutation).typedColourFin = target ↔
      cert.typedColourFin = target ∘ permutation := by
  rw [typedColourFin_relabel]
  constructor
  · intro h
    funext port
    have hp := congrFun h (permutation port)
    simpa [Function.comp_def] using hp
  · intro h
    funext port
    have hp := congrFun h (permutation.symm port)
    simpa [Function.comp_def] using hp

/-- After rotating the external ports `steps` times, the typed colouring is `target` exactly when
    the original typed colouring is `target` rotated `steps` times. -/
theorem typedColourFin_rotateExternalN_eq_iff
    (steps : ℕ) (cert : PaletteFlagGadget palette gadget)
    (target : Fin n → Fin 2) :
    (cert.rotateExternalN steps).typedColourFin = target ↔
      cert.typedColourFin =
        rotateAssignmentN (domainCardinality := 2) steps target := by
  induction steps generalizing gadget with
  | zero => rfl
  | succ steps ih =>
      change
        ((cert.relabel (finRotate n)).rotateExternalN steps).typedColourFin =
            target ↔
          cert.typedColourFin =
            rotateAssignmentN (domainCardinality := 2) (steps + 1)
              target
      rw [ih (cert.relabel (finRotate n)),
        typedColourFin_relabel_eq_iff]
      rfl

/-- Casting the port count keeps the typed colours. -/
theorem typedColourFin_castPortCount {m : ℕ}
    (cert : PaletteFlagGadget palette gadget)
    (hcount : n = m) :
    (cert.castPortCount hcount).typedColourFin =
      cert.typedColourFin ∘ Fin.cast hcount.symm := by
  cases hcount
  rfl

/-- The typed colours of a juxtaposition are the typed colours of the first gadget followed by
    those of the second. -/
theorem typedColourFin_juxtapose {m : ℕ}
    {second : OrderedGadget F d m}
    (firstCert : PaletteFlagGadget palette gadget)
    (secondCert : PaletteFlagGadget palette second) :
    (firstCert.juxtapose secondCert).typedColourFin =
      Fin.append firstCert.typedColourFin secondCert.typedColourFin := by
  funext port
  refine Fin.addCases (fun old => ?_) (fun old => ?_) port
  · simpa [typedColourFin] using congrArg colourFin
      (congrFun (typedColour_juxtapose firstCert secondCert)
        (Fin.castAdd m old))
  · simpa [typedColourFin] using congrArg colourFin
      (congrFun (typedColour_juxtapose firstCert secondCert)
        (Fin.natAdd n old))

/-- Standard colours on the ordered boundary of an `input → output`
gadget. -/
def standardColour (input output : ℕ) : Fin (input + output) → Bool :=
  Fin.addCases (fun _ => false) (fun _ => true)

/-- The standard colours of an operator boundary, as elements of `Fin 2`. -/
def standardColourFin (input output : ℕ) :
    Fin (input + output) → Fin 2 :=
  colourFin ∘ standardColour input output

/-- In the standard colouring of an operator boundary, a port is coloured `true` exactly when it is
    an output port. -/
theorem standardColour_apply (input output : ℕ)
    (port : Fin (input + output)) :
    standardColour input output port = decide (input ≤ port.val) := by
  refine Fin.addCases (fun old => ?_) (fun old => ?_) port
  · have hlt : ¬ input ≤ (Fin.castAdd output old).val := by
      simpa only [Fin.val_castAdd] using Nat.not_le.mpr old.isLt
    simp [standardColour]
  · have hle : input ≤ (Fin.natAdd input old).val := by
      simp only [Fin.val_natAdd]
      omega
    simp [standardColour, Fin.addCases_right]

/-- The standard colouring is the operator assignment. -/
theorem standardColourFin_eq_operatorAssignment (width : ℕ) :
    standardColourFin width width =
      operatorAssignment (domainCardinality := 2) width
        (fun _ => 1) (fun _ => 0) := by
  funext port
  refine Fin.addCases (fun old => ?_) (fun old => ?_) port
  · simp [standardColourFin, standardColour,
      operatorAssignment, colourFin]
  · change colourFin
        (Fin.addCases (fun _ : Fin width => false)
          (fun _ : Fin width => true) (Fin.natAdd width old)) =
        Fin.append (fun _ : Fin width => (0 : Fin 2))
          ((fun _ : Fin width => (1 : Fin 2)) ∘ Fin.revPerm)
          (Fin.natAdd width old)
    rw [Fin.addCases_right, Fin.append_right]
    rfl

/-- The flag certificate has the homogeneous input/output colours
required by the ordinary rectangular matrix interface. -/
def IsStandard {input output : ℕ}
    {gadget : OrderedGadget F d (input + output)}
    (cert : PaletteFlagGadget palette gadget) : Prop :=
  cert.typedColour = standardColour input output

/-- A flag gadget is standard exactly when its typed colours are standard. -/
theorem isStandard_iff_fin {input output : ℕ}
    {gadget : OrderedGadget F d (input + output)}
    (cert : PaletteFlagGadget palette gadget) :
    cert.IsStandard ↔
      cert.typedColourFin = standardColourFin input output := by
  constructor
  · intro h
    exact congrArg (fun word => colourFin ∘ word) h
  · intro h
    funext port
    exact colourFin_injective (congrFun h port)

/-- For a standard flag gadget with `input` inputs, the colour of a boundary point is `true`
    exactly when its index is at least `input`. -/
theorem isStandard_boundaryColour {input output : ℕ}
    {gadget : OrderedGadget F d (input + output)}
    (cert : PaletteFlagGadget palette gadget)
    (hstandard : cert.IsStandard)
    (boundary : Fin gadget.shape.boundaryCount) :
    cert.boundaryColour boundary = decide (input ≤ boundary.val) := by
  have h := congrFun hstandard (gadget.boundaryEquiv boundary)
  change cert.boundaryColour
      (gadget.codePort (gadget.boundaryEquiv boundary)) =
    standardColour input output (gadget.boundaryEquiv boundary) at h
  rw [show gadget.codePort (gadget.boundaryEquiv boundary) = boundary from
    gadget.boundaryEquiv.symm_apply_apply boundary] at h
  rw [standardColour_apply] at h
  simpa only [gadget.boundaryEquiv_val] using h

/-- Side-by-side placement preserves the homogeneous input/output
boundary convention. -/
theorem isStandard_horizontalJuxtapose
    {firstWidth secondWidth : ℕ}
    {first : OrderedGadget F d (firstWidth + firstWidth)}
    {second : OrderedGadget F d (secondWidth + secondWidth)}
    (firstCert : PaletteFlagGadget palette first)
    (secondCert : PaletteFlagGadget palette second)
    (hfirst : firstCert.IsStandard)
    (hsecond : secondCert.IsStandard) :
    (firstCert.horizontalJuxtapose secondCert).IsStandard := by
  let width := firstWidth + secondWidth
  let hcount :
      (firstWidth + firstWidth) + (secondWidth + secondWidth) =
        width + width := by omega
  let target : Fin (width + width) → Fin 2 :=
    standardColourFin width width
  let oldTarget :
      Fin ((firstWidth + firstWidth) + (secondWidth + secondWidth)) →
        Fin 2 := target ∘ Fin.cast hcount
  let middleTarget :=
    rotateAssignmentN (domainCardinality := 2)
      (firstWidth + secondWidth + secondWidth) oldTarget
  have hfirstWord : firstCert.typedColourFin =
      rotateAssignmentN (domainCardinality := 2) firstWidth
        (middleTarget ∘ Fin.castAdd (secondWidth + secondWidth)) := by
    have h := OrderedGadget.horizontalFirst_assignment
      (domainCardinality := 2) firstWidth secondWidth hcount
      (fun _ : Fin width => (1 : Fin 2))
      (fun _ : Fin width => (0 : Fin 2))
    have hs := (firstCert.isStandard_iff_fin).mp hfirst
    rw [standardColourFin_eq_operatorAssignment] at hs
    rw [hs]
    have hconst :
        operatorAssignment firstWidth
          ((fun _ : Fin width => (1 : Fin 2)) ∘ Fin.castAdd secondWidth)
          ((fun _ : Fin width => (0 : Fin 2)) ∘ Fin.castAdd secondWidth) =
        operatorAssignment firstWidth
          (fun _ => (1 : Fin 2)) (fun _ => (0 : Fin 2)) := rfl
    rw [hconst] at h
    simpa [middleTarget, oldTarget, target, width,
      standardColourFin_eq_operatorAssignment] using h.symm
  have hfirstRot :=
    (typedColourFin_rotateExternalN_eq_iff firstWidth firstCert
      (middleTarget ∘ Fin.castAdd (secondWidth + secondWidth))).2
        hfirstWord
  have hsecondWord : secondCert.typedColourFin =
      middleTarget ∘ Fin.natAdd (firstWidth + firstWidth) := by
    have h := OrderedGadget.horizontalSecond_assignment
      (domainCardinality := 2) firstWidth secondWidth hcount
      (fun _ : Fin width => (1 : Fin 2))
      (fun _ : Fin width => (0 : Fin 2))
    have hs := (secondCert.isStandard_iff_fin).mp hsecond
    rw [standardColourFin_eq_operatorAssignment] at hs
    rw [hs]
    have hconst :
        operatorAssignment secondWidth
          ((fun _ : Fin width => (1 : Fin 2)) ∘ Fin.natAdd firstWidth)
          ((fun _ : Fin width => (0 : Fin 2)) ∘ Fin.natAdd firstWidth) =
        operatorAssignment secondWidth
          (fun _ => (1 : Fin 2)) (fun _ => (0 : Fin 2)) := rfl
    rw [hconst] at h
    simpa [middleTarget, oldTarget, target, width,
      standardColourFin_eq_operatorAssignment] using h.symm
  let joined := (firstCert.rotateExternalN firstWidth).juxtapose secondCert
  have hjoined : joined.typedColourFin = middleTarget := by
    change ((firstCert.rotateExternalN firstWidth).juxtapose
      secondCert).typedColourFin = middleTarget
    rw [typedColourFin_juxtapose, hfirstRot,
      hsecondWord]
    exact Fin.append_castAdd_natAdd
  have hrot :=
    (typedColourFin_rotateExternalN_eq_iff
      (firstWidth + secondWidth + secondWidth)
      joined oldTarget).2 hjoined
  apply (isStandard_iff_fin (firstCert.horizontalJuxtapose secondCert)).2
  change ((joined.rotateExternalN
    (firstWidth + secondWidth + secondWidth)).castPortCount hcount).typedColourFin =
      target
  rw [typedColourFin_castPortCount, hrot]
  funext port
  change target (Fin.cast hcount (Fin.cast hcount.symm port)) = target port
  simp

/-- The empty gadget is standard. -/
theorem empty_isStandard (palette : Palette F d) :
    IsStandard (input := 0) (output := 0)
      (PaletteFlagGadget.empty palette) := by
  funext port
  exact port.elim0

/-- The strand gadget is standard. -/
theorem strand_isStandard (palette : Palette F d) :
    IsStandard (input := 1) (output := 1)
      (PaletteFlagGadget.strand palette) := by
  have hport (port : Fin 2) :
      (OrderedGadget.strand F d).codePort port = port :=
    rfl
  funext port
  fin_cases port <;>
    simp [typedColour, standardColour,
      PaletteFlagGadget.strand, hport] <;> decide

/-- The actual width-`w` identity row is a well-typed palette gadget for
every finite domain and every fixed palette, including empty palettes. -/
theorem identity_isStandard (palette : Palette F d) :
    ∀ width,
      (PaletteFlagGadget.identity palette width).IsStandard := by
  intro width
  induction width with
  | zero => exact empty_isStandard palette
  | succ width ih =>
      exact isStandard_horizontalJuxtapose
        (firstWidth := width) (secondWidth := 1)
        (PaletteFlagGadget.identity palette width)
        (PaletteFlagGadget.strand palette) ih
        (strand_isStandard palette)

/-- Colours in the four boundary blocks before closing a middle interface:
outer input, first output, second input, outer output. -/
def middleColour (left remaining index : ℕ) : Bool :=
  if index < left then false
  else if index < left + remaining then true
  else if index < left + remaining + remaining then false
  else true

/-- The gadget has the standard colours with the remaining wires in the middle. -/
def IsMiddleStandard {left right remaining : ℕ}
    {gadget : OrderedGadget F d
      (left + remaining + remaining + right)}
    (cert : PaletteFlagGadget palette gadget) : Prop :=
  ∀ boundary : Fin gadget.shape.boundaryCount,
    cert.boundaryColour boundary =
      middleColour left remaining boundary.val

/-- The left selected middle port is coloured `true`. -/
theorem middleColour_leftSelected (left remaining : ℕ) :
    middleColour left (remaining + 1) (left + remaining) = true := by
  simp [middleColour]

/-- The right selected middle port is coloured `false`. -/
theorem middleColour_rightSelected (left remaining : ℕ) :
    middleColour left (remaining + 1) (left + remaining + 1) = false := by
  simp [middleColour]
  omega

/-- The surviving middle ports keep their colours. -/
theorem middleColour_survivor (left remaining old new : ℕ)
    (hleft : old ≠ left + remaining)
    (hright : old ≠ left + remaining + 1)
    (hnew : new = if old < left + remaining then old else old - 2) :
    middleColour left (remaining + 1) old =
      middleColour left remaining new := by
  by_cases hbefore : old < left + remaining
  · have heq : new = old := by simpa [hbefore] using hnew
    rw [heq]
    unfold middleColour
    split_ifs <;> simp_all <;> omega
  · have heq : new = old - 2 := by simpa [hbefore] using hnew
    rw [heq]
    have hlarge : left + remaining + 2 ≤ old := by omega
    unfold middleColour
    split_ifs <;> simp_all <;> omega

/-- Casting the port count keeps a certificate middle standard. -/
theorem isMiddleStandard_castPortCount_of_word
    {left right remaining m : ℕ}
    {source : OrderedGadget F d m}
    (cert : PaletteFlagGadget palette source)
    (hcount : m = left + remaining + remaining + right)
    (hword : ∀ port : Fin m,
      cert.typedColour port = middleColour left remaining port.val) :
    (cert.castPortCount hcount).IsMiddleStandard := by
  cases hcount
  intro boundary
  have h := hword (source.boundaryEquiv boundary)
  change cert.boundaryColour boundary =
    middleColour left remaining boundary.val
  change cert.boundaryColour
    (source.codePort (source.boundaryEquiv boundary)) =
      middleColour left remaining (source.boundaryEquiv boundary).val at h
  rw [show source.codePort (source.boundaryEquiv boundary) = boundary
    from source.boundaryEquiv.symm_apply_apply boundary] at h
  rw [source.boundaryEquiv_val boundary] at h
  exact h

/-- The juxtaposed boundary has four consecutive colour blocks. -/
theorem isMiddleStandard_juxtapose
    {left middle right : ℕ}
    {first : OrderedGadget F d (left + middle)}
    {second : OrderedGadget F d (middle + right)}
    (firstCert : PaletteFlagGadget palette first)
    (secondCert : PaletteFlagGadget palette second)
    (hfirst : firstCert.IsStandard)
    (hsecond : secondCert.IsStandard) :
    ((firstCert.juxtapose secondCert).castPortCount
      (by omega : (left + middle) + (middle + right) =
        left + middle + middle + right)).IsMiddleStandard := by
  let hcount : (left + middle) + (middle + right) =
      left + middle + middle + right := by omega
  have hword (port : Fin ((left + middle) + (middle + right))) :
      (firstCert.juxtapose secondCert).typedColour port =
        middleColour left middle port.val := by
    refine Fin.addCases (fun old => ?_) (fun old => ?_) port
    · have h := congrFun (typedColour_juxtapose firstCert secondCert)
        (Fin.castAdd (middle + right) old)
      have hs := congrFun hfirst old
      rw [standardColour_apply] at hs
      simp only [Fin.append_left] at h
      rw [h, hs]
      simp only [Fin.val_castAdd]
      unfold middleColour
      split_ifs <;> simp_all
    · have h := congrFun (typedColour_juxtapose firstCert secondCert)
        (Fin.natAdd (left + middle) old)
      have hs := congrFun hsecond old
      rw [standardColour_apply] at hs
      simp only [Fin.append_right] at h
      rw [h, hs]
      simp only [Fin.val_natAdd]
      unfold middleColour
      split_ifs <;> simp_all <;> omega
  exact isMiddleStandard_castPortCount_of_word
    (firstCert.juxtapose secondCert) hcount hword

/-- One nested interface contraction preserves the four-block colours. -/
def middleStep
    (left right remaining : ℕ)
    {source : OrderedGadget F d
      (left + (remaining + 1) + (remaining + 1) + right)}
    (cert : PaletteFlagGadget palette source)
    (hpattern : cert.IsMiddleStandard) :
    PaletteFlagGadget palette
      (source.middleStep left right remaining) := by
  let first := OrderedGadget.middleLeftIndex left right remaining
  let second := OrderedGadget.middleRightIndex left right remaining
  have hopposite : cert.boundaryColour (source.codePort first) ≠
      cert.boundaryColour (source.codePort second) := by
    have hfirst := hpattern (source.codePort first)
    have hsecond := hpattern (source.codePort second)
    rw [codePort_val] at hfirst hsecond
    simp only [first, second, OrderedGadget.middleLeftIndex,
      OrderedGadget.middleRightIndex,
      middleColour_leftSelected,
      middleColour_rightSelected] at hfirst hsecond
    change cert.boundaryColour (source.codePort first) = true at hfirst
    change cert.boundaryColour (source.codePort second) = false at hsecond
    rw [hfirst, hsecond]
    decide
  let closed := cert.closePair first second
    (OrderedGadget.middleLeftIndex_ne_rightIndex left right remaining)
    hopposite
  exact closed.castPortCount (by omega)

/-- A middle step keeps a gadget middle standard. -/
theorem middleStep_isMiddleStandard
    (left right remaining : ℕ)
    {source : OrderedGadget F d
      (left + (remaining + 1) + (remaining + 1) + right)}
    (cert : PaletteFlagGadget palette source)
    (hpattern : cert.IsMiddleStandard) :
    (cert.middleStep left right remaining hpattern).IsMiddleStandard := by
  let first := OrderedGadget.middleLeftIndex left right remaining
  let second := OrderedGadget.middleRightIndex left right remaining
  let p := source.codePort first
  let q := source.codePort second
  let hd := OrderedGadget.middleLeftIndex_ne_rightIndex left right remaining
  let e := removeTwoEquivOfDistinct p q (source.codePort_ne hd)
  let closed := cert.closePair first second hd
    (by
      have hfirst := hpattern p
      have hsecond := hpattern q
      simp only [p, q, codePort_val, first, second,
        OrderedGadget.middleLeftIndex,
        OrderedGadget.middleRightIndex,
        middleColour_leftSelected, middleColour_rightSelected]
        at hfirst hsecond
      change cert.boundaryColour (source.codePort first) = true at hfirst
      change cert.boundaryColour (source.codePort second) = false at hsecond
      rw [hfirst, hsecond]
      decide)
  have hword (port : Fin
      ((left + (remaining + 1) + (remaining + 1) + right) - 2)) :
      closed.typedColour port = middleColour left remaining port.val := by
    let b := (source.closePair first second hd).codePort port
    let old := (e.symm b).val
    have hleft : old.val ≠ left + remaining := by
      intro heq
      have hp : old = p := Fin.ext (by simpa [p, first,
        OrderedGadget.middleLeftIndex, codePort_val] using heq)
      exact (e.symm b).property.1 hp
    have hright : old.val ≠ left + remaining + 1 := by
      intro heq
      have hq : old = q := Fin.ext (by simpa [q, second,
        OrderedGadget.middleRightIndex, codePort_val] using heq)
      exact (e.symm b).property.2 hq
    have hcompress :=
      compressTwo_removeTwoEquivOfDistinct_symm_val p q
        (source.codePort_ne hd) b
    change compressTwo p.val q.val old.val = b.val at hcompress
    have hnew : port.val =
        if old.val < left + remaining then old.val else old.val - 2 := by
      have hpval : p.val = left + remaining := by
        simp [p, first, OrderedGadget.middleLeftIndex]
      have hqval : q.val = left + remaining + 1 := by
        simp [q, second, OrderedGadget.middleRightIndex]
      rw [hpval, hqval] at hcompress
      have hbval : b.val = port.val :=
        PaletteFlagGadget.codePort_val
          (gadget := source.closePair first second hd) port
      rw [hbval] at hcompress
      by_cases hbefore : old.val < left + remaining
      · have hpbelow : ¬ left + remaining < old.val := by omega
        have hqbelow : ¬ left + remaining + 1 < old.val := by omega
        simp only [compressTwo, removedBelow, hpbelow,
          hqbelow, ite_false, Nat.zero_add, Nat.sub_zero] at hcompress
        simpa [hbefore] using hcompress.symm
      · have hlarge : left + remaining + 2 ≤ old.val := by omega
        have hpbelow : left + remaining < old.val := by omega
        have hqbelow : left + remaining + 1 < old.val := by omega
        simp only [compressTwo, removedBelow, hpbelow,
          hqbelow, ite_true] at hcompress
        simpa [hbefore] using hcompress.symm
    have hcolour := hpattern old
    have hsurvive := middleColour_survivor left remaining old.val
      port.val hleft hright hnew
    change cert.boundaryColour old =
      middleColour left (remaining + 1) old.val at hcolour
    change cert.boundaryColour old =
      middleColour left remaining port.val
    exact hcolour.trans hsurvive
  have hcount :
      (left + (remaining + 1) + (remaining + 1) + right) - 2 =
        left + remaining + remaining + right := by omega
  change (closed.castPortCount hcount).IsMiddleStandard
  exact isMiddleStandard_castPortCount_of_word closed hcount hword

/-- Iterating the sound middle contraction certifies the actual Lean
`middleFold` construction. -/
def middleFold (left right : ℕ) :
    (remaining : ℕ) →
    {source : OrderedGadget F d
      (left + remaining + remaining + right)} →
    (cert : PaletteFlagGadget palette source) →
    cert.IsMiddleStandard →
    PaletteFlagGadget palette
      (source.middleFold left right remaining)
  | 0, _, cert, _ => cert.castPortCount (by omega)
  | remaining + 1, _, cert, hpattern =>
      middleFold left right remaining
        (cert.middleStep left right remaining hpattern)
        (middleStep_isMiddleStandard left right remaining cert hpattern)

/-- With no remaining pairs the middle colour is `left ≤ index`. -/
theorem middleColour_zero (left index : ℕ) :
    middleColour left 0 index = decide (left ≤ index) := by
  unfold middleColour
  split_ifs <;> simp_all

/-- Casting the port count keeps a gadget standard. -/
theorem isStandard_castPortCount_of_boundary
    {left right m : ℕ}
    {source : OrderedGadget F d m}
    (cert : PaletteFlagGadget palette source)
    (hcount : m = left + right)
    (hboundary : ∀ boundary : Fin source.shape.boundaryCount,
      cert.boundaryColour boundary = decide (left ≤ boundary.val)) :
    (cert.castPortCount hcount).IsStandard := by
  cases hcount
  funext port
  have h := hboundary (source.codePort port)
  rw [codePort_val] at h
  change cert.typedColour port = standardColour left right port
  exact h.trans (standardColour_apply left right port).symm

/-- Casting a boundary whose ports all have input colour to `input + 0` ports gives a standard
    operator. -/
theorem isStandard_castPortCount_allInput
    {m input : ℕ} {source : OrderedGadget F d m}
    (cert : PaletteFlagGadget palette source)
    (hcount : m = input + 0)
    (hcolour : ∀ boundary, cert.boundaryColour boundary = false) :
    (cert.castPortCount hcount).IsStandard := by
  apply isStandard_castPortCount_of_boundary cert hcount
  intro boundary
  have hb := source.boundaryCount_eq
  have hlt : boundary.val < input := by omega
  have hnot : ¬ input ≤ boundary.val := by omega
  simpa [hnot] using hcolour boundary

/-- After the entire middle interface is closed, the remaining outer
boundary has standard input/output colours. -/
theorem middleFold_isStandard (left right remaining : ℕ)
    {source : OrderedGadget F d
      (left + remaining + remaining + right)}
    (cert : PaletteFlagGadget palette source)
    (hpattern : cert.IsMiddleStandard) :
    (cert.middleFold left right remaining hpattern).IsStandard := by
  induction remaining with
  | zero =>
      change (cert.castPortCount (by omega)).IsStandard
      apply isStandard_castPortCount_of_boundary cert (by omega)
      intro boundary
      simpa only [middleColour_zero] using hpattern boundary
  | succ remaining ih =>
      change (PaletteFlagGadget.middleFold left right remaining
        (cert.middleStep left right remaining hpattern)
        (middleStep_isMiddleStandard left right remaining cert hpattern)).IsStandard
      exact ih (cert.middleStep left right remaining hpattern)
        (middleStep_isMiddleStandard left right remaining cert hpattern)

/-- Fixed-palette certificates compose along a whole rectangular
interface, with the same planar gluing used for operator matrices. -/
def rectangularVerticalCompose {left middle right : ℕ}
    {first : OrderedGadget F d (left + middle)}
    {second : OrderedGadget F d (middle + right)}
    (firstCert : PaletteFlagGadget palette first)
    (secondCert : PaletteFlagGadget palette second)
    (hfirst : firstCert.IsStandard)
    (hsecond : secondCert.IsStandard) :
    PaletteFlagGadget palette
      (first.rectangularVerticalCompose second) :=
  let joined := (firstCert.juxtapose secondCert).castPortCount (by omega)
  joined.middleFold left right middle
    (isMiddleStandard_juxtapose firstCert secondCert hfirst hsecond)

/-- The vertical composite of two standard operators is standard. -/
theorem rectangularVerticalCompose_isStandard
    {left middle right : ℕ}
    {first : OrderedGadget F d (left + middle)}
    {second : OrderedGadget F d (middle + right)}
    (firstCert : PaletteFlagGadget palette first)
    (secondCert : PaletteFlagGadget palette second)
    (hfirst : firstCert.IsStandard)
    (hsecond : secondCert.IsStandard) :
    (firstCert.rectangularVerticalCompose secondCert hfirst hsecond).IsStandard :=
  middleFold_isStandard left right middle
    ((firstCert.juxtapose secondCert).castPortCount (by omega))
    (isMiddleStandard_juxtapose firstCert secondCert hfirst hsecond)

end SymPlGH.Bridge.PaletteFlagGadget

module

public import SymPlGH.Bridge.PaletteNegative.PaletteNegativeBoundaryOpenCSP
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuHadamardRawHolant
public import SymPlGH.Bridge.ReversedPortPaletteDecoder

/-!
# Value of an all-negative direct-copy boundary

This file compares the physical flag contraction with the open CSP
whose variables are the negative copy vertices and free circles.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Problem
open scoped Classical BigOperators

variable {F : Type} [Field F] {n maxArity : ℕ}
variable {right : List (Statement.Signature F 2)}

private theorem caiFuCopySignature_reverse_table
    (arity : ℕ) (bits : Fin arity → Fin 2) :
    (caiFuCopySignature (F := F) arity).table (bits ∘ Fin.rev) =
      (caiFuCopySignature (F := F) arity).table bits := by
  have hconst (state : Fin 2) :
      (bits ∘ Fin.rev = fun _ => state) ↔
        (bits = fun _ => state) := by
    constructor
    · intro h
      funext port
      have hport := congrFun h (Fin.rev port)
      simpa [Function.comp_def] using hport
    · intro h
      subst bits
      rfl
  simp only [caiFuCopySignature, hconst]

private theorem closedPaletteSignature_valid_left_cast
    (palette : Palette F 2) (label : Fin palette.left.length)
    {arity : ℕ}
    (hA : (palette.left.get label).arity = arity)
    (bits : Fin arity → Fin 2) :
    closedPaletteSignature palette arity (false, label.val) bits =
      (palette.left.get label).table
        (fun port => bits (Fin.rev (Fin.cast hA port))) := by
  cases hA
  exact closedPaletteSignature_valid_left palette label bits

private theorem closedPaletteSignature_valid_right_cast
    (palette : Palette F 2) (label : Fin palette.right.length)
    {arity : ℕ}
    (hA : (palette.right.get label).arity = arity)
    (bits : Fin arity → Fin 2) :
    closedPaletteSignature palette arity (true, label.val) bits =
      (palette.right.get label).table
        (fun port => bits (Fin.rev (Fin.cast hA port))) := by
  cases hA
  exact closedPaletteSignature_valid_right palette label bits

private theorem copySignature_table_cast
    (sig : Statement.Signature F 2) (arity : ℕ)
    (h : sig = caiFuCopySignature arity)
    (hA : sig.arity = arity)
    (bits : Fin arity → Fin 2) :
    sig.table (fun port => bits (Fin.rev (Fin.cast hA port))) =
      (caiFuCopySignature arity).table (bits ∘ Fin.rev) := by
  cases h
  rfl

private theorem boundedCopy_decode_left
    (arity : ℕ)
    (label : Fin (caiFuBoundedCopyPalette right maxArity).left.length)
    (hget :
      (caiFuBoundedCopyPalette right maxArity).left.get label =
        caiFuCopySignature (F := F) label.val)
    (hdegree : arity = label.val)
    (bits : Fin arity → Fin 2) :
    closedPaletteSignature (caiFuBoundedCopyPalette right maxArity)
        arity (false, label.val) bits =
      (caiFuCopySignature (F := F) arity).table bits := by
  cases hdegree
  have hA :
      ((caiFuBoundedCopyPalette right maxArity).left.get label).arity =
        label.val := by
    rw [hget]
    rfl
  calc
    _ = ((caiFuBoundedCopyPalette right maxArity).left.get label).table
          (fun port => bits (Fin.rev (Fin.cast hA port))) :=
      closedPaletteSignature_valid_left_cast _ label hA bits
    _ = (caiFuCopySignature (F := F) label.val).table
          (bits ∘ Fin.rev) :=
      copySignature_table_cast _ _ hget hA bits
    _ = _ := caiFuCopySignature_reverse_table (F := F) label.val bits

/-- Every physical negative vertex decodes to the exact direct-copy
table, including a vertex with no ports. -/
theorem PaletteFormalBoundary.leftVertex_copy_table
    (diagram : PaletteFormalBoundary
      (caiFuBoundedCopyPalette right maxArity)
      (fun _ : Fin n => false))
    (left : {vertex : Fin diagram.gadget.shape.vertexCount //
      (diagram.cert.labels vertex).1 = false})
    (bits : Fin (diagram.gadget.shape.arity left.1) → Fin 2) :
    diagram.gadget.signature left.1 bits =
      (caiFuCopySignature (F := F)
        (diagram.gadget.shape.arity left.1)).table bits := by
  have hvalid := diagram.cert.supported left.1
  dsimp only [PaletteLabelValid] at hvalid
  rw [left.2] at hvalid
  obtain ⟨label, hlabel, harity⟩ :=
    (show ∃ label : Fin
        (caiFuBoundedCopyPalette right maxArity).left.length,
      label.val = (diagram.cert.labels left.1).2 ∧
        ((caiFuBoundedCopyPalette right maxArity).left.get label).arity =
          diagram.gadget.shape.arity left.1 from by
      simpa [paletteSide] using hvalid)
  have hget :
      (caiFuBoundedCopyPalette right maxArity).left.get label =
      caiFuCopySignature (F := F) label.val := by
    change (List.range (maxArity + 2) |>.map
      (caiFuCopySignature (F := F)))[label.val] = _
    simp
  have hdegree : diagram.gadget.shape.arity left.1 = label.val := by
    rw [hget] at harity
    exact harity.symm
  rw [diagram.cert.decoded left.1]
  change closedPaletteSignature
    (caiFuBoundedCopyPalette right maxArity) _
    ((diagram.cert.labels left.1).1,
      (diagram.cert.labels left.1).2) bits = _
  rw [left.2]
  rw [← hlabel]
  exact boundedCopy_decode_left (F := F)
    (right := right) (maxArity := maxArity)
    (diagram.gadget.shape.arity left.1) label hget hdegree bits

/-- One oriented physical flag for every right constraint port. -/
def PaletteFormalBoundary.rightPortType
    (diagram : PaletteFormalBoundary
      (caiFuBoundedCopyPalette right maxArity)
      (fun _ : Fin n => false)) : Type :=
  Σ rightVertex : {vertex : Fin diagram.gadget.shape.vertexCount //
    (diagram.cert.labels vertex).1 = true},
    Fin (diagram.gadget.shape.arity rightVertex.1)

/-- `diagram.rightPortType` is finite. -/
noncomputable instance PaletteFormalBoundary.rightPortType_fintype
    (diagram : PaletteFormalBoundary
      (caiFuBoundedCopyPalette right maxArity)
      (fun _ : Fin n => false)) :
    Fintype diagram.rightPortType := by
  unfold PaletteFormalBoundary.rightPortType
  infer_instance

private theorem PaletteFormalBoundary.rightPortFlag_injective
    (diagram : PaletteFormalBoundary
      (caiFuBoundedCopyPalette right maxArity)
      (fun _ : Fin n => false)) :
    Function.Injective (fun port : diagram.rightPortType =>
      diagram.gadget.shape.portFlag port.1.1 port.2) := by
  rintro ⟨first, firstPort⟩ ⟨second, secondPort⟩ heq
  have hvertex : first.1 = second.1 := by
    have hattach := congrArg diagram.gadget.shape.attach heq
    dsimp at hattach
    rw [diagram.gadget.wellFormed.attach_portFlag,
      diagram.gadget.wellFormed.attach_portFlag] at hattach
    exact Sum.inl.inj hattach
  have hfirst : first = second := Subtype.ext hvertex
  subst second
  have hport := diagram.gadget.wellFormed.portFlag_injective
    first.1 heq
  change firstPort = secondPort at hport
  cases hport
  rfl

theorem PaletteFormalBoundary.positivePort_exists
    (diagram : PaletteFormalBoundary
      (caiFuBoundedCopyPalette right maxArity)
      (fun _ : Fin n => false))
    (flag : Fin diagram.gadget.shape.flag_count) :
    ∃ port : diagram.rightPortType,
      diagram.positiveMateFlag flag =
        diagram.gadget.shape.portFlag port.1.1 port.2 := by
  obtain ⟨vertex, port, hright, hflag⟩ :=
    diagram.positiveMateFlag_rightPort flag
  exact ⟨⟨⟨vertex, hright⟩, port⟩, hflag⟩

/-- The right-constraint port selected by either flag of an edge. -/
noncomputable def PaletteFormalBoundary.positivePort
    (diagram : PaletteFormalBoundary
      (caiFuBoundedCopyPalette right maxArity)
      (fun _ : Fin n => false))
    (flag : Fin diagram.gadget.shape.flag_count) :
    diagram.rightPortType :=
  Classical.choose (diagram.positivePort_exists flag)

/-- The mate flag of a flag is the port flag of its positive port. -/
theorem PaletteFormalBoundary.positivePort_flag
    (diagram : PaletteFormalBoundary
      (caiFuBoundedCopyPalette right maxArity)
      (fun _ : Fin n => false))
    (flag : Fin diagram.gadget.shape.flag_count) :
    diagram.positiveMateFlag flag =
      diagram.gadget.shape.portFlag
        (diagram.positivePort flag).1.1
        (diagram.positivePort flag).2 :=
  Classical.choose_spec (diagram.positivePort_exists flag)

/-- A flag and its paired flag have the same positive port. -/
theorem PaletteFormalBoundary.positivePort_pairing
    (diagram : PaletteFormalBoundary
      (caiFuBoundedCopyPalette right maxArity)
      (fun _ : Fin n => false))
    (flag : Fin diagram.gadget.shape.flag_count) :
    diagram.positivePort
        (diagram.gadget.shape.pairing flag) =
      diagram.positivePort flag := by
  apply diagram.rightPortFlag_injective
  change diagram.gadget.shape.portFlag
      (diagram.positivePort
        (diagram.gadget.shape.pairing flag)).1.1
      (diagram.positivePort
        (diagram.gadget.shape.pairing flag)).2 =
    diagram.gadget.shape.portFlag
      (diagram.positivePort flag).1.1
      (diagram.positivePort flag).2
  rw [← diagram.positivePort_flag,
    ← diagram.positivePort_flag]
  exact diagram.positiveMateFlag_pairing flag

/-- The positive port of a right port flag is that port. -/
theorem PaletteFormalBoundary.positivePort_of_right
    (diagram : PaletteFormalBoundary
      (caiFuBoundedCopyPalette right maxArity)
      (fun _ : Fin n => false))
    (port : diagram.rightPortType) :
    diagram.positivePort
        (diagram.gadget.shape.portFlag port.1.1 port.2) = port := by
  apply diagram.rightPortFlag_injective
  change diagram.gadget.shape.portFlag
      (diagram.positivePort
        (diagram.gadget.shape.portFlag port.1.1 port.2)).1.1
      (diagram.positivePort
        (diagram.gadget.shape.portFlag port.1.1 port.2)).2 =
    diagram.gadget.shape.portFlag port.1.1 port.2
  rw [← diagram.positivePort_flag]
  have hcolour := diagram.cert.vertexColour port.1.1 port.2
  change diagram.cert.flagColour
      (diagram.gadget.shape.portFlag port.1.1 port.2) =
    (diagram.cert.labels port.1.1).1 at hcolour
  rw [port.1.2] at hcolour
  simp [PaletteFormalBoundary.positiveMateFlag, hcolour]

/-- Colour each physical flag by the unique positive port of its edge. -/
noncomputable def PaletteFormalBoundary.flagsFromRightPorts
    (diagram : PaletteFormalBoundary
      (caiFuBoundedCopyPalette right maxArity)
      (fun _ : Fin n => false))
    (colours : diagram.rightPortType → Fin 2) :
    Fin diagram.gadget.shape.flag_count → Fin 2 :=
  fun flag => colours (diagram.positivePort flag)

/-- The flag colouring from right ports agrees on paired flags. -/
theorem PaletteFormalBoundary.flagsFromRightPorts_pairing
    (diagram : PaletteFormalBoundary
      (caiFuBoundedCopyPalette right maxArity)
      (fun _ : Fin n => false))
    (colours : diagram.rightPortType → Fin 2)
    (flag : Fin diagram.gadget.shape.flag_count) :
    diagram.flagsFromRightPorts colours
        (diagram.gadget.shape.pairing flag) =
      diagram.flagsFromRightPorts colours flag := by
  simp [PaletteFormalBoundary.flagsFromRightPorts,
    diagram.positivePort_pairing]

/-- Pairing-compatible flag colours are canonically the colours on
the ordered right-vertex ports. -/
noncomputable def PaletteFormalBoundary.rightPortColourEquiv
    (diagram : PaletteFormalBoundary
      (caiFuBoundedCopyPalette right maxArity)
      (fun _ : Fin n => false)) :
    {flags : Fin diagram.gadget.shape.flag_count → Fin 2 //
      ∀ flag, flags (diagram.gadget.shape.pairing flag) = flags flag} ≃
      (diagram.rightPortType → Fin 2) where
  toFun flags port := flags.1
    (diagram.gadget.shape.portFlag port.1.1 port.2)
  invFun colours := ⟨diagram.flagsFromRightPorts colours,
    diagram.flagsFromRightPorts_pairing colours⟩
  left_inv flags := by
    apply Subtype.ext
    funext flag
    change flags.1 (diagram.gadget.shape.portFlag
      (diagram.positivePort flag).1.1
      (diagram.positivePort flag).2) = flags.1 flag
    rw [← diagram.positivePort_flag]
    cases hcolour : diagram.cert.flagColour flag with
    | true => simp [PaletteFormalBoundary.positiveMateFlag, hcolour]
    | false =>
        simpa [PaletteFormalBoundary.positiveMateFlag, hcolour]
          using flags.2 flag
  right_inv colours := by
    funext port
    change colours
      (diagram.positivePort
        (diagram.gadget.shape.portFlag port.1.1 port.2)) =
      colours port
    rw [diagram.positivePort_of_right]

/-- Copy is the sum over its vertex colour of the portwise equality
indicator. This formula also gives `2` at arity zero. -/
theorem caiFuCopySignature_table_eq_sum_colour
    (arity : ℕ) (bits : Fin arity → Fin 2) :
    (caiFuCopySignature (F := F) arity).table bits =
      ∑ colour : Fin 2,
        if ∀ port, bits port = colour then (1 : F) else 0 := by
  rw [Fin.sum_univ_two]
  simp only [caiFuCopySignature, funext_iff]

/-- The owner of the positive port of a boundary flag is that boundary port. -/
theorem PaletteFormalBoundary.positivePort_boundary_owner
    (diagram : PaletteFormalBoundary
      (caiFuBoundedCopyPalette right maxArity)
      (fun _ : Fin n => false))
    (boundary : Fin diagram.gadget.shape.boundaryCount) :
    diagram.rightPortOwner
      (diagram.positivePort
        (diagram.gadget.shape.boundaryFlag boundary)).1
      (diagram.positivePort
        (diagram.gadget.shape.boundaryFlag boundary)).2 =
      Sum.inl (diagram.gadget.boundaryEquiv boundary) := by
  let port := diagram.positivePort
    (diagram.gadget.shape.boundaryFlag boundary)
  have hpair : diagram.gadget.shape.pairing
      (diagram.gadget.shape.boundaryFlag boundary) =
      diagram.gadget.shape.portFlag port.1.1 port.2 := by
    have h := diagram.positivePort_flag
      (diagram.gadget.shape.boundaryFlag boundary)
    simpa [port, PaletteFormalBoundary.positiveMateFlag,
      diagram.allNegative_flagColour boundary] using h
  exact diagram.rightPortOwner_of_boundary port.1 port.2
    boundary hpair

/-- The owner of the positive port of a left port flag is that left vertex. -/
theorem PaletteFormalBoundary.positivePort_left_owner
    (diagram : PaletteFormalBoundary
      (caiFuBoundedCopyPalette right maxArity)
      (fun _ : Fin n => false))
    (left : {vertex : Fin diagram.gadget.shape.vertexCount //
      (diagram.cert.labels vertex).1 = false})
    (leftPort : Fin (diagram.gadget.shape.arity left.1)) :
    diagram.rightPortOwner
      (diagram.positivePort
        (diagram.gadget.shape.portFlag left.1 leftPort)).1
      (diagram.positivePort
        (diagram.gadget.shape.portFlag left.1 leftPort)).2 =
      Sum.inr (Sum.inl left) := by
  let port := diagram.positivePort
    (diagram.gadget.shape.portFlag left.1 leftPort)
  have hcolour := diagram.cert.vertexColour left.1 leftPort
  change diagram.cert.flagColour
      (diagram.gadget.shape.portFlag left.1 leftPort) =
    (diagram.cert.labels left.1).1 at hcolour
  rw [left.2] at hcolour
  have hforward : diagram.gadget.shape.pairing
      (diagram.gadget.shape.portFlag left.1 leftPort) =
      diagram.gadget.shape.portFlag port.1.1 port.2 := by
    have h := diagram.positivePort_flag
      (diagram.gadget.shape.portFlag left.1 leftPort)
    simpa [port, PaletteFormalBoundary.positiveMateFlag,
      hcolour] using h
  have hback : diagram.gadget.shape.pairing
      (diagram.gadget.shape.portFlag port.1.1 port.2) =
      diagram.gadget.shape.portFlag left.1 leftPort := by
    rw [← hforward]
    exact diagram.gadget.wellFormed.pairing_involutive _
  exact diagram.rightPortOwner_of_left port.1 port.2
    left leftPort hback

private theorem sum_copy_constraints
    {E B L : Type} [Fintype E] [Fintype B] [Fintype L]
    {Ports : L → Type} [∀ left, Fintype (Ports left)]
    (boundary : B → Fin 2)
    (boundaryPort : B → E)
    (leftPort : (left : L) → Ports left → E)
    (target : (L → Fin 2) → E → Fin 2)
    (hiff : ∀ colours leftColours,
      ((∀ b, colours (boundaryPort b) = boundary b) ∧
        (∀ left port,
          colours (leftPort left port) = leftColours left)) ↔
        colours = target leftColours)
    (weight : (E → Fin 2) → F) :
    (∑ colours : E → Fin 2,
      (if ∀ b, colours (boundaryPort b) = boundary b
        then (1 : F) else 0) *
      (∏ left : L,
        ∑ colour : Fin 2,
          if ∀ port : Ports left,
            colours (leftPort left port) = colour
          then (1 : F) else 0) *
      weight colours) =
    ∑ leftColours : L → Fin 2, weight (target leftColours) := by
  classical
  have hprod (colours : E → Fin 2)
      (leftColours : L → Fin 2) :
      (∏ left : L,
        if ∀ port : Ports left,
          colours (leftPort left port) = leftColours left
        then (1 : F) else 0) =
      if ∀ left port,
          colours (leftPort left port) = leftColours left
      then 1 else 0 := by
    by_cases hall : ∀ left port,
        colours (leftPort left port) = leftColours left
    · simp [hall]
    · push Not at hall
      obtain ⟨left, port, hbad⟩ := hall
      rw [ite_eq_right (by
        intro h
        exact hbad (h left port))]
      apply Finset.prod_eq_zero (Finset.mem_univ left)
      rw [ite_eq_right]
      intro h
      exact hbad (h port)
  have hdelta (colours : E → Fin 2)
      (leftColours : L → Fin 2) :
      (if ∀ b, colours (boundaryPort b) = boundary b
        then (1 : F) else 0) *
      (∏ left : L,
        if ∀ port : Ports left,
          colours (leftPort left port) = leftColours left
        then (1 : F) else 0) =
      if colours = target leftColours then 1 else 0 := by
    rw [hprod]
    by_cases hb : ∀ b, colours (boundaryPort b) = boundary b
    · by_cases hl : ∀ left port,
          colours (leftPort left port) = leftColours left
      · have heq := (hiff colours leftColours).mp ⟨hb, hl⟩
        rw [ite_eq_left hb, ite_eq_left hl, ite_eq_left heq]
        simp
      · have hne : colours ≠ target leftColours := by
          intro heq
          exact hl ((hiff colours leftColours).mpr heq).2
        simp [hb, hl, hne]
    · have hne : colours ≠ target leftColours := by
        intro heq
        exact hb ((hiff colours leftColours).mpr heq).1
      simp [hb, hne]
  calc
    _ = ∑ colours : E → Fin 2,
          ∑ leftColours : L → Fin 2,
            ((if ∀ b, colours (boundaryPort b) = boundary b
              then (1 : F) else 0) *
              (∏ left : L,
                if ∀ port : Ports left,
                  colours (leftPort left port) = leftColours left
                then (1 : F) else 0)) * weight colours := by
      apply Finset.sum_congr rfl
      intro colours _
      rw [Fintype.prod_sum]
      simp [Finset.sum_mul, Finset.mul_sum]
    _ = ∑ leftColours : L → Fin 2,
          ∑ colours : E → Fin 2,
            (if colours = target leftColours then (1 : F) else 0) *
              weight colours := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro leftColours _
      apply Finset.sum_congr rfl
      intro colours _
      rw [hdelta]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro leftColours _
      simp

/-- Right-port colours determined by the exposed boundary and one
colour per negative copy vertex. A circle has no right port, so its
placeholder branch is never inspected. -/
noncomputable def PaletteFormalBoundary.rightPortColourOf
    (diagram : PaletteFormalBoundary
      (caiFuBoundedCopyPalette right maxArity)
      (fun _ : Fin n => false))
    (boundary : Fin n → Fin 2)
    (leftColours :
      {vertex : Fin diagram.gadget.shape.vertexCount //
        (diagram.cert.labels vertex).1 = false} → Fin 2)
    (port : diagram.rightPortType) : Fin 2 :=
  Sum.elim boundary (Sum.elim leftColours (fun _ => 0))
    (diagram.rightPortOwner port.1 port.2)

/-- A right port colouring is determined by the boundary and left colourings. -/
theorem PaletteFormalBoundary.rightPortColourOf_iff
    (diagram : PaletteFormalBoundary
      (caiFuBoundedCopyPalette right maxArity)
      (fun _ : Fin n => false))
    (boundary : Fin n → Fin 2)
    (colours : diagram.rightPortType → Fin 2)
    (leftColours :
      {vertex : Fin diagram.gadget.shape.vertexCount //
        (diagram.cert.labels vertex).1 = false} → Fin 2) :
    ((∀ b : Fin diagram.gadget.shape.boundaryCount,
        colours (diagram.positivePort
          (diagram.gadget.shape.boundaryFlag b)) =
          boundary (diagram.gadget.boundaryEquiv b)) ∧
      (∀ (left : {vertex : Fin diagram.gadget.shape.vertexCount //
          (diagram.cert.labels vertex).1 = false})
          (port : Fin (diagram.gadget.shape.arity left.1)),
        colours (diagram.positivePort
          (diagram.gadget.shape.portFlag left.1 port)) =
          leftColours left)) ↔
      colours = diagram.rightPortColourOf boundary leftColours := by
  constructor
  · rintro ⟨hboundary, hleft⟩
    funext port
    change colours port =
      Sum.elim boundary (Sum.elim leftColours (fun _ => 0))
        (diagram.rightPortOwner port.1 port.2)
    cases howner : diagram.rightPortOwner port.1 port.2 with
    | inl b =>
        let oldB := diagram.gadget.boundaryEquiv.symm b
        have hvalid := diagram.rightPortOwner_valid port.1 port.2
        rw [howner] at hvalid
        change diagram.gadget.shape.pairing
          (diagram.gadget.shape.portFlag port.1.1 port.2) =
            diagram.gadget.shape.boundaryFlag oldB at hvalid
        have hport :
            port = diagram.positivePort
              (diagram.gadget.shape.boundaryFlag oldB) := by
          calc
            port = diagram.positivePort
                (diagram.gadget.shape.portFlag port.1.1 port.2) :=
              (diagram.positivePort_of_right port).symm
            _ = diagram.positivePort
                (diagram.gadget.shape.pairing
                  (diagram.gadget.shape.portFlag port.1.1 port.2)) :=
              (diagram.positivePort_pairing _).symm
            _ = diagram.positivePort
                (diagram.gadget.shape.boundaryFlag oldB) := by
              rw [hvalid]
        change colours port = boundary b
        rw [hport]
        simpa [oldB] using hboundary oldB
    | inr internal =>
        cases internal with
        | inl left =>
            have hvalid := diagram.rightPortOwner_valid port.1 port.2
            rw [howner] at hvalid
            obtain ⟨leftPort, hpair⟩ := hvalid
            have hport :
                port = diagram.positivePort
                  (diagram.gadget.shape.portFlag left.1 leftPort) := by
              calc
                port = diagram.positivePort
                    (diagram.gadget.shape.portFlag port.1.1 port.2) :=
                  (diagram.positivePort_of_right port).symm
                _ = diagram.positivePort
                    (diagram.gadget.shape.pairing
                      (diagram.gadget.shape.portFlag port.1.1 port.2)) :=
                  (diagram.positivePort_pairing _).symm
                _ = diagram.positivePort
                    (diagram.gadget.shape.portFlag left.1 leftPort) := by
                  rw [hpair]
            change colours port = leftColours left
            rw [hport]
            exact hleft left leftPort
        | inr circle =>
            have hvalid := diagram.rightPortOwner_valid port.1 port.2
            rw [howner] at hvalid
            exact False.elim hvalid
  · intro heq
    subst colours
    constructor
    · intro b
      rw [show diagram.rightPortColourOf boundary leftColours
        (diagram.positivePort
          (diagram.gadget.shape.boundaryFlag b)) =
        boundary (diagram.gadget.boundaryEquiv b) from by
          change Sum.elim boundary
            (Sum.elim leftColours (fun _ => 0))
            (diagram.rightPortOwner
              (diagram.positivePort
                (diagram.gadget.shape.boundaryFlag b)).1
              (diagram.positivePort
                (diagram.gadget.shape.boundaryFlag b)).2) = _
          rw [diagram.positivePort_boundary_owner b]
          rfl]
    · intro left port
      change Sum.elim boundary
        (Sum.elim leftColours (fun _ => 0))
        (diagram.rightPortOwner
          (diagram.positivePort
            (diagram.gadget.shape.portFlag left.1 port)).1
          (diagram.positivePort
            (diagram.gadget.shape.portFlag left.1 port)).2) = _
      rw [diagram.positivePort_left_owner left port]
      rfl

private theorem sum_guard_subtype_equiv
    {A B : Type} [Fintype A] [Fintype B]
    (P Q : A → Prop) (weight : A → F)
    (equiv : B ≃ {a : A // P a}) :
    (∑ a : A, if P a ∧ Q a then weight a else 0) =
      ∑ b : B, if Q (equiv b).1 then
        weight (equiv b).1 else 0 := by
  classical
  calc
    _ = ∑ a ∈ Finset.univ.filter P,
          if Q a then weight a else 0 := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro a _
      by_cases hp : P a <;> simp [hp]
    _ = ∑ a : {a : A // P a},
          if Q a.1 then weight a.1 else 0 := by
      rw [← Finset.sum_subtype_eq_sum_filter,
        Finset.subtype_univ]
    _ = _ := by
      exact (Fintype.sum_equiv equiv
        (fun b => if Q (equiv b).1 then
          weight (equiv b).1 else 0)
        (fun a => if Q a.1 then weight a.1 else 0)
        (fun _ => rfl)).symm

/-- Product of actual right-vertex factors at one oriented-edge
colouring, with the physical port order. -/
noncomputable def PaletteFormalBoundary.rightPortWeight
    (diagram : PaletteFormalBoundary
      (caiFuBoundedCopyPalette right maxArity)
      (fun _ : Fin n => false))
    (colours : diagram.rightPortType → Fin 2) : F :=
  ∏ rightVertex : {vertex : Fin diagram.gadget.shape.vertexCount //
      (diagram.cert.labels vertex).1 = true},
    diagram.gadget.signature rightVertex.1
      (fun port => colours ⟨rightVertex, port⟩)

/-- Product of actual left-copy factors at one oriented-edge
colouring. Nullary vertices are retained in this product. -/
noncomputable def PaletteFormalBoundary.leftPortWeight
    (diagram : PaletteFormalBoundary
      (caiFuBoundedCopyPalette right maxArity)
      (fun _ : Fin n => false))
    (colours : diagram.rightPortType → Fin 2) : F :=
  ∏ leftVertex : {vertex : Fin diagram.gadget.shape.vertexCount //
      (diagram.cert.labels vertex).1 = false},
    diagram.gadget.signature leftVertex.1
      (fun port => colours
        (diagram.positivePort
          (diagram.gadget.shape.portFlag leftVertex.1 port)))

/-- The assignment weight splits over the right ports. -/
theorem PaletteFormalBoundary.assignmentWeight_rightPort_split
    (diagram : PaletteFormalBoundary
      (caiFuBoundedCopyPalette right maxArity)
      (fun _ : Fin n => false))
    (colours : diagram.rightPortType → Fin 2) :
    (diagram.gadget.shape.denote diagram.gadget.wellFormed
      diagram.gadget.signature).assignmentWeight
        (diagram.flagsFromRightPorts colours) =
      diagram.leftPortWeight colours *
        diagram.rightPortWeight colours := by
  classical
  let vertexWeight : Fin diagram.gadget.shape.vertexCount → F :=
    fun vertex => diagram.gadget.signature vertex
      (fun port => colours
        (diagram.positivePort
          (diagram.gadget.shape.portFlag vertex port)))
  have hsplit := Fintype.prod_subtype_mul_prod_subtype
    (fun vertex : Fin diagram.gadget.shape.vertexCount =>
      (diagram.cert.labels vertex).1 = false) vertexWeight
  change (∏ vertex, vertexWeight vertex) =
    diagram.leftPortWeight colours *
      diagram.rightPortWeight colours
  rw [← hsplit]
  congr 1
  let e :
        {vertex : Fin diagram.gadget.shape.vertexCount //
          ¬ (diagram.cert.labels vertex).1 = false} ≃
        {vertex : Fin diagram.gadget.shape.vertexCount //
          (diagram.cert.labels vertex).1 = true} :=
      Equiv.subtypeEquiv (Equiv.refl _) (by
        intro vertex
        cases h : (diagram.cert.labels vertex).1 <;> simp [h])
  apply Fintype.prod_equiv e
    (fun vertex => vertexWeight vertex.1)
    (fun vertex => diagram.gadget.signature vertex.1
      (fun port => colours ⟨vertex, port⟩))
  intro vertex
  change diagram.gadget.signature vertex.1
    (fun port => colours
      (diagram.positivePort
        (diagram.gadget.shape.portFlag vertex.1 port))) =
    diagram.gadget.signature (e vertex).1
      (fun port => colours ⟨e vertex, port⟩)
  have hvertex : (e vertex).1 = vertex.1 := rfl
  change diagram.gadget.signature vertex.1
    (fun port => colours
      (diagram.positivePort
        (diagram.gadget.shape.portFlag vertex.1 port))) =
    diagram.gadget.signature vertex.1
      (fun port => colours ⟨e vertex, port⟩)
  congr 1
  funext port
  have hp := congrArg colours
    (diagram.positivePort_of_right
      (⟨e vertex, port⟩ : diagram.rightPortType))
  change colours (diagram.positivePort
      (diagram.gadget.shape.portFlag vertex.1 port)) =
    colours ⟨e vertex, port⟩ at hp
  exact hp

/-- The actual half-edge sum, reindexed by the ordered right ports.
The free-circle scalar is still explicit at this stage. -/
theorem PaletteFormalBoundary.sourceValue_eq_rightPortSum
    (diagram : PaletteFormalBoundary
      (caiFuBoundedCopyPalette right maxArity)
      (fun _ : Fin n => false))
    (boundary : Fin n → Fin 2) :
    diagram.sourceValue boundary =
      ∑ colours : diagram.rightPortType → Fin 2,
        if ∀ b : Fin diagram.gadget.shape.boundaryCount,
            colours (diagram.positivePort
              (diagram.gadget.shape.boundaryFlag b)) =
              boundary (diagram.gadget.boundaryEquiv b)
        then (2 : F) ^ diagram.gadget.shape.circles *
          diagram.leftPortWeight colours *
          diagram.rightPortWeight colours
        else 0 := by
  classical
  let H := diagram.gadget.shape.denote diagram.gadget.wellFormed
    diagram.gadget.signature
  let P : (Fin diagram.gadget.shape.flag_count → Fin 2) → Prop :=
    fun flags => ∀ flag,
      flags (diagram.gadget.shape.pairing flag) = flags flag
  let Q : (Fin diagram.gadget.shape.flag_count → Fin 2) → Prop :=
    fun flags => ∀ b,
      flags (diagram.gadget.shape.boundaryFlag b) =
        boundary (diagram.gadget.boundaryEquiv b)
  let weight : (Fin diagram.gadget.shape.flag_count → Fin 2) → F :=
    fun flags => (2 : F) ^ diagram.gadget.shape.circles *
      H.assignmentWeight flags
  have hsum := sum_guard_subtype_equiv P Q weight
    diagram.rightPortColourEquiv.symm
  calc
    diagram.sourceValue boundary =
        ∑ flags : Fin diagram.gadget.shape.flag_count → Fin 2,
          if P flags ∧ Q flags then weight flags else 0 := by
      unfold PaletteFormalBoundary.sourceValue
        OrderedGadget.evaluate HalfEdge.evaluate
      apply Finset.sum_congr rfl
      intro flags _
      have hiff : H.Compatible flags
          (boundary ∘ diagram.gadget.boundaryEquiv) ↔
          P flags ∧ Q flags := Iff.rfl
      by_cases h : P flags ∧ Q flags
      · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
        rfl
      · rw [ite_eq_right (fun hc => h (hiff.mp hc)), ite_eq_right h]
    _ = ∑ colours : diagram.rightPortType → Fin 2,
          if Q (diagram.rightPortColourEquiv.symm colours).1
          then weight (diagram.rightPortColourEquiv.symm colours).1
          else 0 := by
      convert hsum using 1
      · apply Finset.sum_congr rfl
        intro flags _
        by_cases h : P flags ∧ Q flags <;> simp [h]
      · apply Finset.sum_congr rfl
        intro colours _
        by_cases h : Q (diagram.rightPortColourEquiv.symm colours).1 <;>
          simp [h]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro colours _
      have hweight := diagram.assignmentWeight_rightPort_split colours
      change (if ∀ b,
          colours (diagram.positivePort
            (diagram.gadget.shape.boundaryFlag b)) =
            boundary (diagram.gadget.boundaryEquiv b)
        then (2 : F) ^ diagram.gadget.shape.circles *
          H.assignmentWeight (diagram.flagsFromRightPorts colours)
        else 0) = _
      rw [hweight]
      simp only [mul_assoc]

/-- The left port weight is a sum over copies. -/
theorem PaletteFormalBoundary.leftPortWeight_eq_copySum
    (diagram : PaletteFormalBoundary
      (caiFuBoundedCopyPalette right maxArity)
      (fun _ : Fin n => false))
    (colours : diagram.rightPortType → Fin 2) :
    diagram.leftPortWeight colours =
      ∏ left : {vertex : Fin diagram.gadget.shape.vertexCount //
          (diagram.cert.labels vertex).1 = false},
        ∑ colour : Fin 2,
          if ∀ port : Fin (diagram.gadget.shape.arity left.1),
              colours (diagram.positivePort
                (diagram.gadget.shape.portFlag left.1 port)) =
                colour
          then (1 : F) else 0 := by
  apply Fintype.prod_congr
  intro left
  exact (diagram.leftVertex_copy_table left _).trans
    (caiFuCopySignature_table_eq_sum_colour
      (F := F) (diagram.gadget.shape.arity left.1) _)

/-- The physical contraction after the copy sums have been eliminated.
The remaining scalar is exactly one Boolean choice per free circle. -/
theorem PaletteFormalBoundary.sourceValue_eq_leftColourSum
    (diagram : PaletteFormalBoundary
      (caiFuBoundedCopyPalette right maxArity)
      (fun _ : Fin n => false))
    (boundary : Fin n → Fin 2) :
    diagram.sourceValue boundary =
      (2 : F) ^ diagram.gadget.shape.circles *
        ∑ leftColours :
            ({vertex : Fin diagram.gadget.shape.vertexCount //
              (diagram.cert.labels vertex).1 = false} → Fin 2),
          diagram.rightPortWeight
            (diagram.rightPortColourOf boundary leftColours) := by
  classical
  rw [diagram.sourceValue_eq_rightPortSum boundary]
  let cap : F := (2 : F) ^ diagram.gadget.shape.circles
  let boundaryPort : Fin diagram.gadget.shape.boundaryCount →
      diagram.rightPortType :=
    fun b => diagram.positivePort
      (diagram.gadget.shape.boundaryFlag b)
  let leftPort :
      (left : {vertex : Fin diagram.gadget.shape.vertexCount //
        (diagram.cert.labels vertex).1 = false}) →
        Fin (diagram.gadget.shape.arity left.1) →
          diagram.rightPortType :=
    fun left port => diagram.positivePort
      (diagram.gadget.shape.portFlag left.1 port)
  have hcollapse := sum_copy_constraints
    (F := F) (boundary ∘ diagram.gadget.boundaryEquiv)
    boundaryPort leftPort
    (diagram.rightPortColourOf boundary)
    (fun colours leftColours =>
      diagram.rightPortColourOf_iff boundary colours leftColours)
    diagram.rightPortWeight
  have hcollapse' :
      (∑ colours : diagram.rightPortType → Fin 2,
        ((if ∀ b,
          colours (boundaryPort b) =
            boundary (diagram.gadget.boundaryEquiv b)
          then (1 : F) else 0) *
        (∏ left,
          ∑ colour : Fin 2,
            if ∀ port,
              colours (leftPort left port) = colour
            then (1 : F) else 0) *
        diagram.rightPortWeight colours)) =
      ∑ leftColours,
        diagram.rightPortWeight
          (diagram.rightPortColourOf boundary leftColours) := by
    convert hcollapse using 1
    · apply Finset.sum_congr rfl
      intro colours _
      by_cases h : ∀ b,
        colours (boundaryPort b) =
          boundary (diagram.gadget.boundaryEquiv b)
      · rw [ite_eq_left h,
          ite_eq_left (by simpa [Function.comp_def] using h)]
        simp only [one_mul]
        apply congrArg (fun x : F => x * diagram.rightPortWeight colours)
        apply Finset.prod_congr (by ext; simp)
        intro left _
        apply Finset.sum_congr (by ext; simp)
        intro colour _
        by_cases hc : ∀ port,
          colours (leftPort left port) = colour <;>
          simp [hc]
      · rw [ite_eq_right h,
          ite_eq_right (by simpa [Function.comp_def] using h)]
        simp
    · apply Finset.sum_congr (by ext; simp)
      intro leftColours _
      rfl
  calc
    _ = cap *
        (∑ colours : diagram.rightPortType → Fin 2,
          ((if ∀ b,
            colours (boundaryPort b) =
              boundary (diagram.gadget.boundaryEquiv b)
            then (1 : F) else 0) *
          (∏ left,
            ∑ colour : Fin 2,
              if ∀ port,
                colours (leftPort left port) = colour
              then (1 : F) else 0) *
          diagram.rightPortWeight colours)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro colours _
      rw [diagram.leftPortWeight_eq_copySum colours]
      change (if ∀ b,
          colours (boundaryPort b) =
            boundary (diagram.gadget.boundaryEquiv b)
        then cap *
          (∏ left,
            ∑ colour : Fin 2,
              if ∀ port,
                colours (leftPort left port) = colour
              then (1 : F) else 0) *
          diagram.rightPortWeight colours
        else 0) =
          cap *
            ((if ∀ b,
              colours (boundaryPort b) =
                boundary (diagram.gadget.boundaryEquiv b)
              then (1 : F) else 0) *
            (∏ left,
              ∑ colour : Fin 2,
                if ∀ port,
                  colours (leftPort left port) = colour
                then (1 : F) else 0) *
            diagram.rightPortWeight colours)
      by_cases h : ∀ b,
        colours (boundaryPort b) =
          boundary (diagram.gadget.boundaryEquiv b) <;>
        simp [h, mul_assoc]
    _ = _ := congrArg (fun x : F => cap * x) hcollapse'

/-- The colour of a right port is read from its owner. -/
theorem PaletteFormalBoundary.rightPortColourOf_owner
    (diagram : PaletteFormalBoundary
      (caiFuBoundedCopyPalette right maxArity)
      (fun _ : Fin n => false))
    (boundary : Fin n → Fin 2)
    (leftColours :
      {vertex : Fin diagram.gadget.shape.vertexCount //
        (diagram.cert.labels vertex).1 = false} → Fin 2)
    (circleColours : Fin diagram.gadget.shape.circles → Fin 2)
    (port : diagram.rightPortType) :
    diagram.rightPortColourOf boundary leftColours port =
      Sum.elim boundary (Sum.elim leftColours circleColours)
        (diagram.rightPortOwner port.1 port.2) := by
  change Sum.elim boundary (Sum.elim leftColours (fun _ => 0))
      (diagram.rightPortOwner port.1 port.2) = _
  cases howner : diagram.rightPortOwner port.1 port.2 with
  | inl b => rfl
  | inr internal =>
      cases internal with
      | inl left => rfl
      | inr circle =>
          have hvalid := diagram.rightPortOwner_valid port.1 port.2
          rw [howner] at hvalid
          exact False.elim hvalid

/-- The physical right-product at a determined edge colouring is
literally the open-CSP constraint product. The equality is independent
of circle colours because no right port belongs to a free circle. -/
theorem PaletteFormalBoundary.rightPortWeight_eq_openCSPWeight
    (diagram : PaletteFormalBoundary
      (caiFuBoundedCopyPalette right maxArity)
      (fun _ : Fin n => false))
    (boundary : Fin n → Fin 2)
    (leftColours :
      {vertex : Fin diagram.gadget.shape.vertexCount //
        (diagram.cert.labels vertex).1 = false} → Fin 2)
    (circleColours : Fin diagram.gadget.shape.circles → Fin 2) :
    diagram.rightPortWeight
        (diagram.rightPortColourOf boundary leftColours) =
      diagram.toOpenCSPWitness.weight boundary
        (Sum.elim leftColours circleColours) := by
  unfold PaletteFormalBoundary.rightPortWeight
    OpenCSPWitness.weight
  apply Fintype.prod_congr
  intro rightVertex
  have hA := diagram.rightCSPLabel_arity rightVertex
  have hindex := diagram.rightCSPLabel_val rightVertex
  rw [diagram.cert.decoded rightVertex.1]
  change closedPaletteSignature
      (caiFuBoundedCopyPalette right maxArity)
      (diagram.gadget.shape.arity rightVertex.1)
      ((diagram.cert.labels rightVertex.1).1,
        (diagram.cert.labels rightVertex.1).2)
      (fun port => diagram.rightPortColourOf boundary leftColours
        ⟨rightVertex, port⟩) = _
  rw [rightVertex.2, ← hindex]
  rw [closedPaletteSignature_valid_right_cast
    (caiFuBoundedCopyPalette right maxArity)
    (diagram.rightCSPLabel rightVertex) hA]
  change (right.get (diagram.rightCSPLabel rightVertex)).table
      (fun port => diagram.rightPortColourOf boundary leftColours
        ⟨rightVertex, Fin.rev (Fin.cast hA port)⟩) =
    (right.get (diagram.rightCSPLabel rightVertex)).table
      (fun port => Sum.elim boundary
        (Sum.elim leftColours circleColours)
        (diagram.rightPortOwner rightVertex
          (Fin.rev (Fin.cast hA port))))
  congr 1
  funext port
  exact diagram.rightPortColourOf_owner boundary leftColours
    circleColours ⟨rightVertex, Fin.rev (Fin.cast hA port)⟩

/-- Exact semantic value of every all-negative bounded-copy gadget as
its extracted open CSP witness. Nullary copy vertices contribute their
two independent choices; each free circle is a separate CSP variable. -/
theorem PaletteFormalBoundary.toOpenCSPWitness_value_eq_sourceValue
    (diagram : PaletteFormalBoundary
      (caiFuBoundedCopyPalette right maxArity)
      (fun _ : Fin n => false))
    (boundary : Fin n → Fin 2) :
    diagram.toOpenCSPWitness.value boundary =
      diagram.sourceValue boundary := by
  classical
  rw [diagram.sourceValue_eq_leftColourSum boundary]
  let Left := {vertex : Fin diagram.gadget.shape.vertexCount //
    (diagram.cert.labels vertex).1 = false}
  let Circle := Fin diagram.gadget.shape.circles
  let e : (diagram.cspInternal → Fin 2) ≃
      (Left → Fin 2) × (Circle → Fin 2) :=
    Equiv.sumArrowEquivProdArrow Left Circle (Fin 2)
  let W := diagram.toOpenCSPWitness
  letI : Fintype diagram.cspInternal := by
    unfold PaletteFormalBoundary.cspInternal
    infer_instance
  change (∑ internal : diagram.cspInternal → Fin 2,
      W.weight boundary internal) = _
  calc
    _ = ∑ pair : (Left → Fin 2) × (Circle → Fin 2),
          W.weight boundary (Sum.elim pair.1 pair.2) := by
      apply Fintype.sum_equiv e
      intro internal
      have heq : Sum.elim (e internal).1 (e internal).2 =
          internal := by
        funext x
        cases x <;> rfl
      rw [heq]
    _ = ∑ leftColours : Left → Fin 2,
          ∑ circleColours : Circle → Fin 2,
            diagram.rightPortWeight
              (diagram.rightPortColourOf boundary leftColours) := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro leftColours _
      apply Finset.sum_congr rfl
      intro circleColours _
      exact (diagram.rightPortWeight_eq_openCSPWeight
        boundary leftColours circleColours).symm
    _ = (2 : F) ^ diagram.gadget.shape.circles *
          ∑ leftColours : Left → Fin 2,
            diagram.rightPortWeight
              (diagram.rightPortColourOf boundary leftColours) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro leftColours _
      rw [Finset.sum_const]
      simp [Circle, Fintype.card_fin,
        nsmul_eq_mul]

end SymPlGH.Bridge

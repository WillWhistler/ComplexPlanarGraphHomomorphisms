module

public import SymPlGH.Even.Direct.Even.EvenIslandRays
public import SymPlGH.Even.Direct.Route.RouteDatumAt
public import SymPlGH.Even.OriginalFrame

/-!
# The ray families of the two shores at the route

Section 14 (the table realizes `G_f` up to a fixed reading of the boundary and a scalar, so finite type gives
finitely many rays; the tables are fixed; finite type at the original frame), Theorem 14.1 (every coupon is fixed at
one type).

On the replay table of the route at every typing the messages of the placed branches are a family for the ray table of
each shore (`routeTable_rayFamily`): the field decoders of the seed of the route are actual (`routeInputs_spec`), and a
cyclic finite raw type of the datum gives FRT at the original frame (`original_frt_of_cyclic`). Every decoder of the
table reads one input word, its type word (`routeTypeWord`), and has the symbol of zero on every other word
(`routeTypeWord_offType`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.CopyPartition SymPlGH.TwoSorted FieldReaderCycle

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

/-- **The messages of the placed branches of the replay table of the route are a family for the ray table of each
shore** (Section 14), at a cyclic finite raw type of the datum: the decoders of the shore are
placed or vanish, the unit is the empty product, the family is closed under the COPY product and the wraps by the old
letters, and its rays are finite by FRT at the six physical ends. -/
theorem routeTable_rayFamily [DecidableEq (routeLetters X).K.K] {n : ℕ} (Cp : FramedCyclicPresentation D n)
    (finite : Cp.HasFiniteRawType) (R : RouteTyping) (s : Bool) :
    (routeTable X R).RayFamily s ((routeTable X R).placedGrams D.residuePalette (routeLetters X).ι
      (routeLetters X).fine (routeLetters X).embed (routeLetters X).current s) :=
  (routeTableInputs X).replayTable_rayFamily (route_fd X) R (routeInputs_spec X R).1
    (fun _ w => Cp.original_frt_of_cyclic finite w) s

/-- **The type word of a decoder of the replay table of the route** (Theorem 14.1: every coupon is fixed at one type):
the input word off which the decoder vanishes; the empty word at a label that is not a decoder of the shore. -/
def routeTypeWord (R : RouteTyping) (s : Bool) (l : ℕ) : Word :=
  if h : l ∈ (routeTable X R).decoders s then
    ((routeTableInputs X).replayTable_decoder_offType (route_fd X) R s l h).choose
  else []

/-- **The ray of a decoder of the replay table of the route is the symbol of zero off its type word** (Section 14: the
tables are fixed). -/
theorem routeTypeWord_offType [DecidableEq (routeLetters X).K.K] (R : RouteTyping) :
    ∀ s, ∀ l ∈ (routeTable X R).decoders s, ∀ Z : Word, Z ≠ routeTypeWord X R s l →
      (routeTable X R).decoderRay s l Z = none := by
  intro s l hl Z hZ
  unfold routeTypeWord at hZ
  split at hZ
  · rename_i h
    exact ReplayTable.decoderRay_eq_none _
      (((routeTableInputs X).replayTable_decoder_offType (route_fd X) R s l h).choose_spec Z hZ)
  · contradiction

end SymPlGH.Record.Direct

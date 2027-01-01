module

public import SymPlGH.Paper.Section14PlusRotSeamLeaves
public import SymPlGH.Paper.Section14PlusRotLocalSim

/-!
# The step of the simulation at the map of a rotated form (Lemma 14.36, with Lemma 14.43)

At the map of a rotated form `.rotMap tR tL j k` the expansion (`PlusCatalogue.nodePlus`) and the disc with the seams
(`rotMapDisc'`) are keyed by `rotTextKeys` and `rotDiscKeysS`. The parts of the node in the family with the seams
(`nodePartsWith … rotMapDisc'`) are those of its disc (`discParts`).

* `RotMapPartsSim`: the parts of the node simulate its expansion, whenever the parts of the map of its form do;
* `nodeSimStepWith_rotMap`: the step of the induction of the simulation at the node (`NodeSimStepWith`);
* `RotListOne`: the valuations that give the local tensors of the inclusions and of the seams, which have no key of the
  expansion, the list `1` or nothing.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Composite SymPlGH.Evaluation.Odd.Record

attribute [local instance] Classical.propDecidable

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (ws : WordProgram) {d : ℕ}

/-- **The valuations at the local tensors of the map of a rotated form that have no key of the expansion**: the list
`1` (its code `c₁`) or nothing at every key `.rot i j none`. -/
def RotListOne (c₁ : Fin d) : Set (PlusVarKey → Option (Fin d)) :=
  {α | ∀ i j, α (.rot i j none) = none ∨ α (.rot i j none) = some c₁}

/-- **The parts of the map of a rotated form simulate its expansion** (with the legs `legT` of the expansion and
`legD` of the discs): whenever the parts of the map `j` of its form simulate the expansion of `j`, the parts of the node
in the family with the seams simulate the expansion of the node, keyed by `rotTextKeys` and `rotDiscKeysS`. -/
def RotMapPartsSim (Dt : PTData P.R.signature d) (X : CompressedExpansion P.R.signature)
    (A : Set (PlusVarKey → Option (Fin d))) (legT legD : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
    (cands : Bool → List Letter) (legs : ℕ → Option (List Item × List Item)) (G : List ℕ) (i tR tL j k : ℕ) : Prop :=
  ∀ (env : ℕ → Option (CExpr P.R.signature)) (penv : ℕ → NodeParts P) (envK : ℕ → List PlusVarKey)
    (envKP : ℕ → KeyParts),
    (∀ j', PartsSim Cat ws Dt X A (env j') (envK j') (penv j') (envKP j')) →
      PartsSim Cat ws Dt X A (Cat.nodePlus ws legT K legs env i (.rotMap tR tL j k))
        (rotTextKeys Cat ws legs i tR tL j k envK)
        (nodePartsWith Cat ws legD K legs G (rotMapDisc' Cat ws legD cands K legs) penv i (.rotMap tR tL j k))
        (KeyParts.ofDisc (rotDiscKeysS Cat ws legD K legs seamJA seamJI i tR tL j k (envKP j).disc))

/-- **The step of the simulation at the map of a rotated form** (`NodeSimStepWith`), for the family with the seams,
the maps of rotated forms keyed by `rotTextKeys` and `rotDiscKeysS`. -/
theorem nodeSimStepWith_rotMap (Dt : PTData P.R.signature d) (X : CompressedExpansion P.R.signature)
    (A : Set (PlusVarKey → Option (Fin d))) (legT legD : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
    (cands : Bool → List Letter) (legs : ℕ → Option (List Item × List Item)) (G : List ℕ) (i tR tL j k : ℕ)
    (hsim : RotMapPartsSim Cat K ws Dt X A legT legD cands legs G i tR tL j k) :
    NodeSimStepWith Cat K ws Dt X A legT legD legs
      (nodePartsWith Cat ws legD K legs G (rotMapDisc' Cat ws legD cands K legs))
      (rotTextKeys Cat ws legs) (rotDiscKeysS Cat ws legD K legs seamJA seamJI) i (.rotMap tR tL j k) := by
  intro _ env penv envK envKP henv
  exact hsim env penv envK envKP henv

/-! ## The local tensors of the seams at the kit are inclusions and their adjoints -/

section Kit

open SymPlGH.Paper.Section14RecordKit SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record
  SymPlGH.TwoSorted FieldReaderCycle

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (B : KitBlocks X) (V : KitBanks B)

/-- **The wire of a seam at the kit is a bank wire in its own orientation.** -/
theorem seamWire_kit {s : Bool} {M : ℕ} {c : Letter} (h : SeamWire (plusCatalogue X B V) s M c) :
    c = (c.1, false) ∧ c.1 ∈ V.banks s := by
  obtain ⟨hw, hi, -⟩ := h
  have hb : c.1 ∈ V.banks s := by
    by_contra hb
    have : (plusCatalogue X B V).inclusion s c = none := by
      show (if c.1 ∈ V.banks s then _ else none) = none
      simp only [hb, ↓reduceIte]
    rw [this] at hi
    cases hi
  refine ⟨?_, hb⟩
  obtain ⟨a, o⟩ := c
  cases o with
  | false => rfl
  | true =>
      exfalso
      have hw' : flatLetter B.wl (a, true) = [(M, true)] := hw
      simp only [flatLetter, ↓reduceIte, V.bankWord s a hb] at hw'
      simp [WordNode.dualWord] at hw'

/-- **The local tensors of a seam at the kit**: the adjoint of the inclusion and the inclusion of a bank wire of the
side in its own orientation. -/
theorem seamAt_kit {ws : WordProgram} {leg : ℕ → ℕ → ℕ → Letter → CExpr (plusDataKit X B V).R.signature}
    {cands : Bool → List Letter} {i ji ja : ℕ} {s : Bool} {M : ℕ} {sp : RotSide (plusDataKit X B V)}
    (h : seamAt (plusCatalogue X B V) ws leg cands i ji ja s M = some sp) :
    ∃ (b : ℕ) (kA kI : Fin (plusDataKit X B V).R.signature.coupons),
      (plusCatalogue X B V).inclusionAdj s (b, false) = some kA ∧
        (plusCatalogue X B V).inclusion s (b, false) = some kI ∧
        sp = ⟨s, ⟨.local, (plusCatalogue X B V).wrapOcc ws (leg i ji) kI ((plusCatalogue X B V).wl (b, false))
            (colourPair (plusCatalogue X B V) s), (plusCatalogue X B V).wl (b, false),
            colourPair (plusCatalogue X B V) s⟩,
          ⟨.local, (plusCatalogue X B V).wrapOcc ws (leg i ja) kA (colourPair (plusCatalogue X B V) s)
            ((plusCatalogue X B V).wl (b, false)), colourPair (plusCatalogue X B V) s,
            (plusCatalogue X B V).wl (b, false)⟩⟩ := by
  unfold seamAt at h
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨c, hc, a, ha, e, he, rfl⟩ := h
  have hsw : SeamWire (plusCatalogue X B V) s M c := (seamWire_spec _ hc).1
  obtain ⟨hc2, -⟩ := seamWire_kit X B V hsw
  obtain ⟨kA, hkA, rfl⟩ := Option.map_eq_some_iff.mp ha
  obtain ⟨kI, hkI, rfl⟩ := Option.map_eq_some_iff.mp he
  rw [hc2] at hkA hkI
  refine ⟨c.1, kA, kI, hkA, hkI, ?_⟩
  rw [← hc2]

end Kit

end SymPlGH.Paper.Section14Record

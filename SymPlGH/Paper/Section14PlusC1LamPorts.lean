module

public import SymPlGH.Paper.Section14PlusC1ArrBnd
public import SymPlGH.Paper.Section14PlusC3RootDiscFacts

/-!
# The local tensors of the family of the disc with seams of the root have bounded ports (Lemma 14.36; Section 14.10)

A local tensor has boundedly many legs (Section 14.10). At a construction (C1) of the family of the disc with seams of
the root with a local tensor `Λ` in its port, the expansion of `Λ` has the port of the disc as its source and the
ports of the discs and the legs of the construction as its target (`expandVars_tgt_eq`); the ports are bounded, the
construction has boundedly many discs and legs of boundedly many letters, or is a construction of one disc at a seam.
So the source and the target of the expansion have at most `c1LamN` letters (`c1LamPorts_bnd`): one width bound for
the programs of the local tensors.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Paper.Section14Composite
open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.Evaluation.Odd.Record SymPlGH.NativeOwner
  SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Section14RecordKit

/-- **The source of a construction (C1) has bounded length**: the ports of its discs and the letters of its legs. -/
theorem body_src_length_le {W A : Type} {M : ℕ} : ∀ b : Body W A, (∀ c ∈ b.family.map Prod.fst, c.port.length ≤ M) →
    b.src.length ≤ b.discs * M + b.legStrings + b.cutRoom
  | .nil, _ => by simp [Body.src]
  | .disc d r, hp => by
      have hd := hp d (by rw [fam_fst_disc]; exact List.mem_append_left _ (self_mem_fam_fst d))
      have ih := body_src_length_le r (fun c hc => hp c (by rw [fam_fst_disc]; exact List.mem_append_right _ hc))
      simp only [Body.src, List.length_append, Body.discs, Body.legStrings, Body.cutRoom, Nat.add_mul, one_mul]
      omega
  | .leg w r, hp => by
      have ih := body_src_length_le r (fun c hc => hp c (by rw [fam_fst_leg]; exact hc))
      have hw : w.length ≤ legRoom w r + 1 := by unfold legRoom; split <;> omega
      simp only [Body.src, List.length_append, Body.discs, Body.legStrings, Body.cutRoom]
      omega

section Concrete

open SymPlGH.Paper.StepsDiscs
open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed SymPlGH.Paper.StepsDirections SymPlGH.Paper.MovingNames
open SymPlGH.Complexity SymPlGH.Complexity.Structured

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'}

set_option quotPrecheck false
set_option hygiene false

/-- The lifted letters of the expansion. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
/-- The class variants. -/
local notation "𝐕" => ClassVariant D DL DR C
/-- The bound of the constructions (C1) of the family of the disc of the root. -/
local notation "𝐁𝐝" => concreteLegBound X + 2 + concreteLegBound X

/-- **The bound of the ports of the local tensors** in the ports of the constructions (C1) of the family of the disc
with seams of the root: the ports of at most `𝐁𝐝 + 1` discs and the letters of the legs. -/
def c1LamN : ℕ := (concreteLegBound X + 2 + concreteLegBound X + 1) * (plusPortBound X + 1) +
  (concreteLegBound X + 2 + concreteLegBound X)

variable {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W)

set_option maxHeartbeats 4000000 in
/-- **The local tensors of the family of the disc with seams of the root have bounded ports** (Lemma 14.36; Section
14.10, 'A local tensor has boundedly many legs'): the source and the target of the expansion of the local tensor in the
port of every construction (C1) of the family have at most `N ≥ c1LamN` letters. -/
theorem c1LamPorts_bnd {N : ℕ} (hN : c1LamN X ≤ N) :
    ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) →
      ∀ Δ, Record.discAt' (concreteCat X) (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r)
          (plusSeamCands X) (recordKit X Cp.tagPeriod) r root = some Δ →
        ∀ (t : ℕ) (δ : Disc Letter (Section14Composite.Piece (plusDataAt X (routeTyping X) (concExtra X))))
          (pos : List Step), Δ.family[t]? = some (δ, pos) →
          ∀ (p : Word) (l : Term Letter (Section14Composite.Piece (plusDataAt X (routeTyping X) (concExtra X))))
            (b : Body Letter (Section14Composite.Piece (plusDataAt X (routeTyping X) (concExtra X)))),
            δ = .local p (some l) b →
            ∀ {u w : List (Fin (plusDataAt X (routeTyping X) (concExtra X)).R.letters)}
              (eΛ : OExpr (plusDataAt X (routeTyping X) (concExtra X)).R.signature u w) (pΛ : List ℕ),
              CExpr.expandVars (plusDataAt X (routeTyping X) (concExtra X)).X
                  ((concreteCat X).plusProgram r.program) (flatten (concreteCat X) r.program l) =
                some (⟨u, w, eΛ⟩, pΛ) → u.length ≤ N ∧ w.length ≤ N := by
  intro x r root h Δ' hΔ' t δ pos hfam p l b hδ u w eΛ pΛ he
  subst hδ
  obtain ⟨hP, hv, -, hpd, -⟩ := plusRootDisc'_facts X H h hΔ'
  have hmem : (Disc.local p (some l) b, pos) ∈ Δ'.family := List.mem_of_getElem? hfam
  obtain ⟨hsub, hδv⟩ := Disc.family_sub (plusKinds (concreteCat X) r.program) Δ' hv _ hmem
  obtain ⟨-, -, hty, hsrc, htgt, -⟩ := hδv
  have hsubl : (Δ'.term (plusKinds (concreteCat X) r.program)).sub (pos ++ [Step.compL]) = some l := by
    rw [Term.sub_append _ _ _ _ hsub]; simp [Disc.term, Term.sub]
  have hdl := partsDen_at_sub hpd hsubl
  obtain ⟨hu, hw⟩ := expandVars_tgt_eq hP hdl hty he
  -- the relation with the disc without seams
  have hrel := discAt'_relR (concreteCat X) (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r)
    (plusSeamCands X) (recordKit X Cp.tagPeriod) r (plusSeamWiresExist X r.program) root
  rw [hΔ'] at hrel
  rcases orel_elim hrel with ⟨h1, -⟩ | ⟨a', Δ, h1, hΔ, hr⟩
  · cases h1
  cases h1
  have hCL := (p2_run_facts H h hΔ).2.2.2.1
  have hself : Disc.local p (some l) b ∈ Δ'.family.map Prod.fst := List.mem_map.mpr ⟨_, hmem, rfl⟩
  have hport : ∀ c ∈ Δ'.family.map Prod.fst, c.port.length ≤ plusPortBound X + 1 := by
    intro c hc
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp hc
    obtain ⟨e₀, he₀, hl⟩ := SeamRel2.port_le (fun _ _ hq => seamPairR_len hq) hr e' he'
    have := portWires_length_le X (hCL.ports e₀ he₀)
    omega
  have hp : ∀ c ∈ b.family.map Prod.fst, c.port.length ≤ plusPortBound X + 1 := fun c hc =>
    hport c (Disc.fam_closed _ _ hself c (by rw [fam_fst_local]; exact List.mem_cons_of_mem _ hc))
  have hpl : p.length ≤ plusPortBound X + 1 := hport _ hself
  have hsrcb := body_src_length_le b hp
  rw [hu, hw, List.length_map, List.length_map, hsrc, htgt]
  unfold c1LamN at hN
  refine ⟨by nlinarith, ?_⟩
  rcases SeamRel2.local_cases hr p (some l) b hself with ⟨b₀, hb₀, hrb⟩ | ⟨d₁, rfl⟩
  · obtain ⟨e₀, he₀, he₀1⟩ := List.mem_map.mp hb₀
    have hs := hCL.bodies e₀ he₀
    rw [he₀1] at hs
    obtain ⟨hs1, hs2⟩ : Body.Small (concreteLegBound X + 2 + concreteLegBound X)
        (concreteLegBound X + 2 + concreteLegBound X) b₀ := hs
    obtain ⟨c1, c2, c3, -⟩ := BodyRel2.counts b b₀ hrb
    have hdm : b.discs * (plusPortBound X + 1) ≤
        (concreteLegBound X + 2 + concreteLegBound X + 1) * (plusPortBound X + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  · simp only [Body.discs, Body.legStrings, Body.cutRoom] at hsrcb
    nlinarith

end Concrete

end SymPlGH.Paper.Section14Record

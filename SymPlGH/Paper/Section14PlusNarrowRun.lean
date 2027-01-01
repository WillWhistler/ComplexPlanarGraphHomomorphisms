module

public import SymPlGH.Paper.Section14PlusDiscMirrorBank
public import SymPlGH.Paper.Section14CompositeLemmaDiscLeg
public import SymPlGH.Paper.Section14PlusSupportFold
public import SymPlGH.Paper.Section14PlusNarrowLocal
public import SymPlGH.Paper.Section14DiscAtomShapesRoot
public import SymPlGH.Paper.Section14CompositeDiscsConcreteRun
public import SymPlGH.Paper.Section14RecordTableLedgerSpellsKit
public import SymPlGH.Paper.Section14RecordKitDetachedReadsMain
public import SymPlGH.Paper.Section14RecordPlusDatumWords
public import SymPlGH.Paper.Section14RecordRotSidesPieces
public import SymPlGH.Paper.Section14RecordPlusValueLegsS
public import SymPlGH.Paper.Section14CompositeNodesValid

/-!
# Short words in the local tensors of the discs of `D⁺` at the outcome of the run (Lemma 14.36)

At an input whose run ends with a record, the local tensor in the port of every disc (C1) of the family of the disc of
the root is a juxtaposition of identities, cups and local tensors of the shapes of the discs (the discs are valid,
Lemma 14.43, and their parts have their shapes, Lemma 14.55). So when its expansion has words of length at most `N`,
every node of the expansion has words of length at most a bound fixed by `N` and the catalogue, and the words of its
identities, cups, caps and tables are short and listed (`plusEntry_narrow`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Paper.StepsDiscs SymPlGH.Paper.Section14Composite
open Matrix SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed SymPlGH.Paper.StepsDirections SymPlGH.Paper.MovingNames
open SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (NB)
open SymPlGH.Paper.Decorations SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.WireSystemRoute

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

local notation "𝐑" => routeTyping X
local notation "𝐞𝐱" => concExtra X
local notation "𝐂" => (concreteCat X : PlusCatalogue (plusDataAt X (routeTyping X) (concExtra X)))
local notation "𝐊" => recordKit X Cp.tagPeriod
/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X 𝐑 𝐞𝐱) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X 𝐑 𝐞𝐱)
/-- The readers of the letters of the datum of the expansion. -/
local notation "𝐫𝐝" => fun a => (plusRD X 𝐑 𝐞𝐱).readerCount a
/-- The readers of the typed letters at the lifts. -/
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X 𝐑 𝐞𝐱 (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) l a
/-- The coupon matrices of the expansion with mirrors. -/
local notation "𝐦𝐌" => routeMatM (plusCore X 𝐑 𝐞𝐱) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K)
/-- The number of the label codes. -/
local notation "𝐝𝐋" => textLabelCount (plusTDatum X 𝐑 𝐞𝐱)


/-- The bound of the lengths at the nodes of the written-out local tensors. -/
def plusBndM (N : ℕ) : ℕ := N + 4 + couponBound (plusDataAt X 𝐑 𝐞𝐱)

/-- The bound of the widths of the expansions of the local tensors. -/
def plusBndN (N : ℕ) : ℕ := plusBndM X N + leafWidth (catLs 𝐂) (plusBndM X N) (plusTrLabel X 𝐑) (plusX X 𝐑 𝐞𝐱)

theorem Term.sub_parts {W A : Type} : ∀ (t : Term W A) (p : List Step) (t' : Term W A), t.sub p = some t' →
    ∀ a ∈ t'.parts, a ∈ t.parts
  | t, [], t', h, a, ha => by simp only [Term.sub, Option.some.injEq] at h; subst h; exact ha
  | .comp f g, Step.compL :: p, t', h, a, ha => by
      simp only [Term.sub] at h; simp [Term.parts, Term.sub_parts f p t' h a ha]
  | .comp f g, Step.compR :: p, t', h, a, ha => by
      simp only [Term.sub] at h; simp [Term.parts, Term.sub_parts g p t' h a ha]
  | .tensor f g, Step.tens_l :: p, t', h, a, ha => by
      simp only [Term.sub] at h; simp [Term.parts, Term.sub_parts f p t' h a ha]
  | .tensor f g, Step.tens_r :: p, t', h, a, ha => by
      simp only [Term.sub] at h; simp [Term.parts, Term.sub_parts g p t' h a ha]
  | .atom _, _ :: _, _, h, _, _ => by simp [Term.sub] at h
  | .ident _, _ :: _, _, h, _, _ => by simp [Term.sub] at h
  | .comp _ _, Step.tens_l :: _, _, h, _, _ => by simp [Term.sub] at h
  | .comp _ _, Step.tens_r :: _, _, h, _, _ => by simp [Term.sub] at h
  | .tensor _ _, Step.compL :: _, _, h, _, _ => by simp [Term.sub] at h
  | .tensor _ _, Step.compR :: _, _, h, _, _ => by simp [Term.sub] at h

theorem Term.sub_idents {W A : Type} : ∀ (t : Term W A) (p : List Step) (t' : Term W A), t.sub p = some t' →
    ∀ w ∈ t'.idents, w ∈ t.idents
  | t, [], t', h, a, ha => by simp only [Term.sub, Option.some.injEq] at h; subst h; exact ha
  | .comp f g, Step.compL :: p, t', h, a, ha => by
      simp only [Term.sub] at h; simp [Term.idents, Term.sub_idents f p t' h a ha]
  | .comp f g, Step.compR :: p, t', h, a, ha => by
      simp only [Term.sub] at h; simp [Term.idents, Term.sub_idents g p t' h a ha]
  | .tensor f g, Step.tens_l :: p, t', h, a, ha => by
      simp only [Term.sub] at h; simp [Term.idents, Term.sub_idents f p t' h a ha]
  | .tensor f g, Step.tens_r :: p, t', h, a, ha => by
      simp only [Term.sub] at h; simp [Term.idents, Term.sub_idents g p t' h a ha]
  | .atom _, _ :: _, _, h, _, _ => by simp [Term.sub] at h
  | .ident _, _ :: _, _, h, _, _ => by simp [Term.sub] at h
  | .comp _ _, Step.tens_l :: _, _, h, _, _ => by simp [Term.sub] at h
  | .comp _ _, Step.tens_r :: _, _, h, _, _ => by simp [Term.sub] at h
  | .tensor _ _, Step.compL :: _, _, h, _, _ => by simp [Term.sub] at h
  | .tensor _ _, Step.compR :: _, _, h, _, _ => by simp [Term.sub] at h

theorem cNarrow_ports {n : ℕ} {S : CouponSignature n} {Ls : List Letter} {B N : ℕ} {X' : CompressedExpansion S}
    {ws : WordProgram} : ∀ c : CExpr S, CNarrow Ls B X' N ws c →
      ∀ q ∈ cPorts c, (spellCode Ls B (portWordAt ws q)).isSome
  | .table _ s t, h, q, hq => by
      simp only [cPorts, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact h.1
      · exact h.2
  | .identity w, h, q, hq => by simp only [cPorts, List.mem_singleton] at hq; subst hq; exact h
  | .cup w, h, q, hq => by simp only [cPorts, List.mem_singleton] at hq; subst hq; exact h
  | .cap w, h, q, hq => by simp only [cPorts, List.mem_singleton] at hq; subst hq; exact h
  | .comp f g, h, q, hq => by
      simp only [cPorts, List.mem_append] at hq
      rcases hq with hq | hq
      · exact cNarrow_ports f h.1 q hq
      · exact cNarrow_ports g h.2 q hq
  | .tensor f g, h, q, hq => by
      simp only [cPorts, List.mem_append] at hq
      rcases hq with hq | hq
      · exact cNarrow_ports f h.1 q hq
      · exact cNarrow_ports g h.2.1 q hq
  | .occ _, _, q, hq => by simp [cPorts] at hq
  | .read _, _, q, hq => by simp [cPorts] at hq
  | .select _, _, q, hq => by simp [cPorts] at hq

set_option maxHeartbeats 8000000 in
/-- **Short words in the local tensors of the discs at the outcome of the run**: at an input whose run ends with a
record, the local tensor in the port of a disc (C1) of the family of the disc of the root whose expansion has words of
length at most `N` has short listed words at its leaves, and its expansion has words of length at most `plusBndN N`
at every node. -/
theorem plusEntry_narrow (S : Section14Concrete X Cp) (N : ℕ) :
    ∀ x r root, (S.pieces.run x).outcome = some (r, root) →
      ∀ Δ, Record.discAt 𝐂 (Record.discLeg 𝐂 𝐊 r) 𝐊 r root = some Δ →
        ∀ (t : ℕ) (δ : Disc Letter (SymPlGH.Paper.Section14Composite.Piece (plusDataAt X 𝐑 𝐞𝐱))) (pos : List Step),
          Δ.family[t]? = some (δ, pos) →
          ∀ (p : Word) (l : Term Letter (SymPlGH.Paper.Section14Composite.Piece (plusDataAt X 𝐑 𝐞𝐱)))
            (b : Body Letter (SymPlGH.Paper.Section14Composite.Piece (plusDataAt X 𝐑 𝐞𝐱))),
            δ = .local p (some l) b →
            ∀ {u w : List (Fin (plusRD X 𝐑 𝐞𝐱).letters)} (eΛ : OExpr (plusRD X 𝐑 𝐞𝐱).signature u w) (pΛ : List ℕ),
              CExpr.expandVars (plusX X 𝐑 𝐞𝐱) (𝐂.plusProgram r.program) (flatten 𝐂 r.program l) =
                some (⟨u, w, eΛ⟩, pΛ) → u.length ≤ N → w.length ≤ N →
                (∀ q ∈ cPorts (flatten 𝐂 r.program l),
                  (spellCode (catLs 𝐂) (plusBndM X N) (portWordAt (𝐂.plusProgram r.program) q)).isSome) ∧
                Narrow (plusBndN X N) eΛ := by
  intro x r root hout Δ hΔ t δ pos hfam p l b hδ u w eΛ pΛ hexp hu hw
  obtain ⟨hcl, -, -, -, hinv, hplus, -, hroot, hlt, -, -⟩ := S.pieces.outcome_spec hout
  have hkit := kit_tableValueHyps X (detachedReads X) Cp.tagPeriod S.pieces.scalars
  have hV : ValueHyps 𝐂 (routeTable X (routeTyping X)).alphabet.dim 𝐊 (routeBlocks X).wl S.pieces.scalars
      (Record.discLeg 𝐂 𝐊 r) r :=
    ⟨hkit.1, hkit.2.1 r.program, legsRead_stdLegS _ _, hinv.backward, hinv.exprsBelow, hinv.typed, hinv.exprTyped,
      fun e he t w hE => by
        rw [hkit.2.2 w]
        exact kit_detachedSpells X (detachedReads X) Cp.tagPeriod hplus.covered e he t w hE,
      S.pieces.outcome_rotSides hout⟩
  have hnc : NoColourLegs 𝐂 𝐊 r := noColourLegs_of (hkit.2.1 r.program) hkit.1.dims.wl
    (fun s => (routeStrand_names X (routeTyping X) s).2) hinv.typed
  have hroot' : root < r.exprs.length := hroot ▸ hlt
  obtain ⟨S', T', hL', -⟩ := hV.typed root hroot'
  obtain ⟨hv, -⟩ := (parts_ok hV hnc root hroot' S' T' hL').1 Δ hΔ
  obtain ⟨hsub, hδv⟩ := Disc.family_sub (plusKinds 𝐂 r.program) Δ hv (δ, pos) (List.mem_of_getElem? hfam)
  subst hδ
  obtain ⟨-, hin, -⟩ := hδv
  have hL : 𝐂.WordsListed r.program := plusCatalogue_wordsListed X (routeBlocks X) (routeBanks X) r.program
  have hF := atomShapes_root 𝐂 𝐊 r hL hV.back hV.below (fun t w m hm hs => by
      have e := (hV.laws.detached r.program t w).1
      rw [hs] at e
      cases e
      exact hV.spells _ hm t w rfl) root
  have hshape := hF.2.1 Δ hΔ
  have hpart : ∀ a ∈ l.parts, a ∈ (Disc.term (plusKinds 𝐂 r.program) Δ).parts := fun a ha =>
    Term.sub_parts _ _ _ hsub a (by simp [Disc.term, Term.parts, ha])
  have hatoms : ∀ a ∈ l.parts, (a.kind = .local → LocalShape 𝐂 r.program a) ∧ 𝐂.Listed a.tgt := by
    intro a ha
    have hm := hpart a ha
    rw [← parts_atomsAt (Cat := 𝐂) (ws := r.program) _ 0] at hm
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hm
    obtain ⟨h1, -, -, h4⟩ := hshape.1 q hq
    exact ⟨fun hk => (h1 hk).2.2.2, h4⟩
  have hids : ∀ v ∈ l.idents, 𝐂.Listed v := fun v hv' =>
    hshape.2 v (Term.sub_idents _ _ _ hsub v (by simp [Disc.term, Term.idents, hv']))
  obtain ⟨hlu, hlw⟩ := expand_len (𝐂.plusProgram r.program) (plusX X 𝐑 𝐞𝐱) (flatten 𝐂 r.program l) hexp
  have hM4 : 4 ≤ plusBndM X N := by unfold plusBndM; omega
  have hMc : couponBound (plusDataAt X 𝐑 𝐞𝐱) ≤ plusBndM X N := by unfold plusBndM; omega
  have hbnd := cBnd_inPort hM4 hMc l hin hatoms hids (by unfold plusBndM; omega) (by unfold plusBndM; omega)
  have hcn := cNarrow_of_cBnd r.program hL (B := plusBndM X N) (N := plusBndN X N) (by omega)
    (by unfold plusBndN; omega) le_rfl _ hbnd
  have htab : ∀ l u v, l ≠ plusTrLabel X 𝐑 → (plusX X 𝐑 𝐞𝐱).table l u v = none := fun l u v hl => by
    show plusTableT X 𝐑 𝐞𝐱 l u v = none
    simp [plusTableT, hl]
  exact ⟨cNarrow_ports _ hcn, narrow_of_cNarrow (catLs 𝐂) (plusBndM X N) (plusTrLabel X 𝐑) (plusX X 𝐑 𝐞𝐱) htab
    (𝐂.plusProgram r.program) (plusBndN X N) (by unfold plusBndN; omega) _ _ _ hexp hcn⟩

set_option maxHeartbeats 4000000 in
theorem inPort_short {ws : WordProgram} :
    ∀ t : Term Letter (SymPlGH.Paper.Section14Composite.Piece (plusDataAt X 𝐑 𝐞𝐱)), InPort (plusKinds 𝐂 ws) t →
      (∀ a ∈ t.parts, 𝐂.Listed a.tgt) → (∀ w ∈ t.idents, 𝐂.Listed w) →
      (∀ w ∈ t.idents, w.length ≤ (cxLen (𝐂.plusProgram ws) (flatten 𝐂 ws t)).1) ∧
      (∀ a ∈ t.parts, a.kind ≠ .local → a.tgt.length ≤ (cxLen (𝐂.plusProgram ws) (flatten 𝐂 ws t)).2)
  | _, .ident w, _, hid => by
      refine ⟨fun v hv => ?_, fun a ha => by simp [Term.parts] at ha⟩
      simp only [Term.idents, List.mem_singleton] at hv
      subst hv
      simp [flatten, cLen_idPorts ws v (hid v (by simp [Term.idents]))]
  | _, .cup Xc, ha, _ => by
      have ht := ha ((plusKinds 𝐂 ws).cup Xc) (by simp [Term.parts])
      have hX : 𝐂.Listed Xc := fun x hx => ht x (by
        show x ∈ Xc ++ WordNode.dualWord Xc
        exact List.mem_append_left _ hx)
      refine ⟨fun v hv => by simp [Term.idents] at hv, fun a h _ => ?_⟩
      simp only [Term.parts, List.mem_singleton] at h
      subst h
      have hc := cLen_cupPiece (ws := ws) hX
      simp only [flatten]
      rw [hc]
      simp [plusKinds, WordNode.dualWord]; omega
  | _, .atom a hloc, _, _ => ⟨fun v hv => by simp [Term.idents] at hv, fun b h hk => by
      simp only [Term.parts, List.mem_singleton] at h; subst h; exact absurd hloc hk⟩
  | _, .tensor (f := f) (g := g) hf hg, ha, hid => by
      obtain ⟨f1, f2⟩ := inPort_short f hf (fun a h => ha a (by simp [Term.parts, h]))
        (fun w h => hid w (by simp [Term.idents, h]))
      obtain ⟨g1, g2⟩ := inPort_short g hg (fun a h => ha a (by simp [Term.parts, h]))
        (fun w h => hid w (by simp [Term.idents, h]))
      refine ⟨fun v hv => ?_, fun a h hk => ?_⟩
      · simp only [Term.idents, List.mem_append] at hv
        simp only [flatten, cxLen]
        rcases hv with hv | hv
        · have := f1 v hv; omega
        · have := g1 v hv; omega
      · simp only [Term.parts, List.mem_append] at h
        simp only [flatten, cxLen]
        rcases h with h | h
        · have := f2 a h hk; omega
        · have := g2 a h hk; omega

set_option maxHeartbeats 8000000 in
/-- **The strings of the local tensors in the ports are short** at the outcome of the run: when the expansion of the
local tensor in the port of a disc (C1) of the family of the disc of the root has words of length at most `N`, every
string of its identities and every target of a part other than a local tensor has at most `N` letters. -/
theorem plusEntry_shortStrings (S : Section14Concrete X Cp) (N : ℕ) :
    ∀ x r root, (S.pieces.run x).outcome = some (r, root) →
      ∀ Δ, Record.discAt 𝐂 (Record.discLeg 𝐂 𝐊 r) 𝐊 r root = some Δ →
        ∀ (t : ℕ) (δ : Disc Letter (SymPlGH.Paper.Section14Composite.Piece (plusDataAt X 𝐑 𝐞𝐱))) (pos : List Step),
          Δ.family[t]? = some (δ, pos) →
          ∀ (p : Word) (l : Term Letter (SymPlGH.Paper.Section14Composite.Piece (plusDataAt X 𝐑 𝐞𝐱)))
            (b : Body Letter (SymPlGH.Paper.Section14Composite.Piece (plusDataAt X 𝐑 𝐞𝐱))),
            δ = .local p (some l) b →
            ∀ {u w : List (Fin (plusRD X 𝐑 𝐞𝐱).letters)} (eΛ : OExpr (plusRD X 𝐑 𝐞𝐱).signature u w) (pΛ : List ℕ),
              CExpr.expandVars (plusX X 𝐑 𝐞𝐱) (𝐂.plusProgram r.program) (flatten 𝐂 r.program l) =
                some (⟨u, w, eΛ⟩, pΛ) → u.length ≤ N → w.length ≤ N →
                (∀ v ∈ l.idents, v.length ≤ N) ∧ (∀ a ∈ l.parts, a.kind ≠ .local → a.tgt.length ≤ N) := by
  intro x r root hout Δ hΔ t δ pos hfam p l b hδ u w eΛ pΛ hexp hu hw
  obtain ⟨hcl, -, -, -, hinv, hplus, -, hroot, hlt, -, -⟩ := S.pieces.outcome_spec hout
  have hkit := kit_tableValueHyps X (detachedReads X) Cp.tagPeriod S.pieces.scalars
  have hV : ValueHyps 𝐂 (routeTable X (routeTyping X)).alphabet.dim 𝐊 (routeBlocks X).wl S.pieces.scalars
      (Record.discLeg 𝐂 𝐊 r) r :=
    ⟨hkit.1, hkit.2.1 r.program, legsRead_stdLegS _ _, hinv.backward, hinv.exprsBelow, hinv.typed, hinv.exprTyped,
      fun e he t w hE => by
        rw [hkit.2.2 w]
        exact kit_detachedSpells X (detachedReads X) Cp.tagPeriod hplus.covered e he t w hE,
      S.pieces.outcome_rotSides hout⟩
  have hnc : NoColourLegs 𝐂 𝐊 r := noColourLegs_of (hkit.2.1 r.program) hkit.1.dims.wl
    (fun s => (routeStrand_names X (routeTyping X) s).2) hinv.typed
  have hroot' : root < r.exprs.length := hroot ▸ hlt
  obtain ⟨S', T', hL', -⟩ := hV.typed root hroot'
  obtain ⟨hv, -⟩ := (parts_ok hV hnc root hroot' S' T' hL').1 Δ hΔ
  obtain ⟨hsub, hδv⟩ := Disc.family_sub (plusKinds 𝐂 r.program) Δ hv (δ, pos) (List.mem_of_getElem? hfam)
  subst hδ
  obtain ⟨-, hin, -⟩ := hδv
  have hL : 𝐂.WordsListed r.program := plusCatalogue_wordsListed X (routeBlocks X) (routeBanks X) r.program
  have hF := atomShapes_root 𝐂 𝐊 r hL hV.back hV.below (fun t w m hm hs => by
      have e := (hV.laws.detached r.program t w).1
      rw [hs] at e
      cases e
      exact hV.spells _ hm t w rfl) root
  have hshape := hF.2.1 Δ hΔ
  have htg : ∀ a ∈ l.parts, 𝐂.Listed a.tgt := by
    intro a ha
    have hm := Term.sub_parts _ _ _ hsub a (by simp [Disc.term, Term.parts, ha])
    rw [← parts_atomsAt (Cat := 𝐂) (ws := r.program) _ 0] at hm
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hm
    exact (hshape.1 q hq).2.2.2
  have hids : ∀ v ∈ l.idents, 𝐂.Listed v := fun v hv' =>
    hshape.2 v (Term.sub_idents _ _ _ hsub v (by simp [Disc.term, Term.idents, hv']))
  obtain ⟨hlu, hlw⟩ := expand_len (𝐂.plusProgram r.program) (plusX X 𝐑 𝐞𝐱) (flatten 𝐂 r.program l) hexp
  obtain ⟨h1, h2⟩ := inPort_short X l hin htg hids
  exact ⟨fun v hv => (h1 v hv).trans (hlu ▸ hu), fun a ha hk => (h2 a ha hk).trans (hlw ▸ hw)⟩

end SymPlGH.Paper.Section14Record

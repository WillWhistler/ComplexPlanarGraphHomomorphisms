module

public import SymPlGH.Paper.Section14PlusC1Q1Final
public import SymPlGH.Paper.Section14PlusC1SeamConcrete

/-!
# The words of the cups of the local tensors of the family of the disc with seams of the root (Lemma 14.36)

The program of the turns of a written-out local tensor (`c1LocTurnsP`) reads the length of the word of a leaf only at
its cups and caps; its turns are those of the local tensor when the words of its cups and caps have at most `N` letters
(`c1LocTurnsP_eq'`). At a construction (C1) of the family of the disc with seams of the root whose local tensor has an
expansion of at most `N` letters on each side, the written-out local tensor has bounded lengths at every node
(`cBnd_inPort`), so the words of its cups and caps have at most `plusBndM N` letters (`c1LeafWords_bnd`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Paper.StepsDiscs SymPlGH.Paper.Section14Composite
open Matrix SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed SymPlGH.Paper.StepsDirections SymPlGH.Paper.MovingNames
open SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (NB BB PB TB windowsProgram windowsProgram_run)
open SymPlGH SymPlGH.Core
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
local notation "𝐂𝐏" => concreteCataloguePrograms X
local notation "𝐊𝐏" => datumKitPrograms X Cp.tagPeriod
local notation "𝐏" => plusDataAt X 𝐑 𝐞𝐱
local notation "𝐬𝐜" => plusSeamCands X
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



open SymPlGH.Paper.Section14Composite (ecAnn map_fst_ecAnn)
open SymPlGH.Record.Direct.CoreProg (wordLens word_length)

/-! ## The turns read with bounded words at the cups and caps -/

/-- **With the words of the cups and caps at most `N` long, the bounded turns of a leaf are its turns.** -/
theorem c1LeafTurnsB_eq' (N : ℕ) (lens : List ℕ) (q : ℕ × (CToken × ℕ))
    (hN : (q.2.1.1 = 4 ∨ q.2.1.1 = 5) → lens.getD q.2.1.2.2.1.1 0 ≤ N) :
    c1LeafTurnsB N lens q = (ecTurnOf (plusLR lens) q.2).zip (leafCarT lens (q.1, q.2.1, 0, 0)) := by
  by_cases h45 : q.2.1.1 = 4 ∨ q.2.1.1 = 5
  · exact c1LeafTurnsB_eq N lens q (hN h45)
  · have e : c1LeafTurnsB N lens q = c1LeafTurnsB (lens.getD q.2.1.2.2.1.1 0) lens q := by
      unfold c1LeafTurnsB
      rw [if_neg h45, if_neg h45]
    rw [e]
    exact c1LeafTurnsB_eq _ lens q le_rfl

theorem c1LocTurnsB_eq' (N : ℕ) (lens : List ℕ) (ann : List (CToken × ℕ))
    (hN : ∀ q ∈ c1LeafTs ann, (q.2.1.1 = 4 ∨ q.2.1.1 = 5) → lens.getD q.2.1.2.2.1.1 0 ≤ N) :
    c1LocTurnsB N lens ann = c1LocTurns lens ann :=
  List.flatMap_congr fun q hq => c1LeafTurnsB_eq' N lens q (hN q hq)

section Turns

variable {I : Type} {eI : BitEncoding I}
  (lamP : Program I (CExpr (plusRD X (routeTyping X) (concExtra X)).signature) eI compressBits)
  (lensP : Program I (List ℕ) eI (listBitEncoding NB)) (N : ℕ)

/-- **The program of the turns of the written-out local tensor prints its turn coordinates zipped with their
carriers**, when the local tensor printed has an expansion and the words of its cups and caps have at most `N`
letters. -/
theorem c1LocTurnsP_eq' (ws : WordProgram) (y : I) {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature}
    {E : Σ u v, OExpr (plusRD X (routeTyping X) (concExtra X)).signature u v} {ps : List ℕ}
    (hlam : lamP.run y = c) (hlens : lensP.run y = wordLens ws)
    (hE : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) ws c = some (E, ps))
    (hN : ∀ e ∈ c1LeafTs (ecAnn (coLW (wordLens ws)) c), (e.2.1.1 = 4 ∨ e.2.1.1 = 5) →
      (wordLens ws).getD e.2.1.2.2.1.1 0 ≤ N) :
    (c1LocTurnsP (c1AnnP X lamP lensP) lensP N).run y =
      (wordCoords ws (plusX X (routeTyping X) (concExtra X)) (plusWp X (routeTyping X) (concExtra X) ws) c).zip
        (hidCarriers X (routeTyping X) (concExtra X) ws c 0) := by
  rw [c1LocTurnsP_run, c1AnnP_run, hlam, hlens, c1LocTurnsB_eq' N _ _ hN]
  exact c1LocTurns_eq X (routeTyping X) (concExtra X) ws c hE

end Turns

/-! ## The words of the cups and caps of a bounded expression -/

/-- **The words of the cups and caps of an expression of bounded lengths are bounded.** -/
theorem cBnd_cupTok {n : ℕ} {S₀ : CouponSignature n} {ws : WordProgram} {M : ℕ} :
    ∀ c : CExpr S₀, CBnd ws M c → ∀ t ∈ c.tokens, (t.1 = 4 ∨ t.1 = 5) → (wordLens ws).getD t.2.2.1.1 0 ≤ M
  | .occ _, _, t, ht, h45 => by simp [CExpr.tokens] at ht; subst ht; simp at h45
  | .read _, _, t, ht, h45 => by simp [CExpr.tokens] at ht; subst ht; simp at h45
  | .table _ _ _, _, t, ht, h45 => by simp [CExpr.tokens] at ht; subst ht; simp at h45
  | .identity _, _, t, ht, h45 => by simp [CExpr.tokens] at ht; subst ht; simp at h45
  | .cup w, h, t, ht, _ => by
      simp only [CExpr.tokens, List.mem_singleton] at ht
      subst ht
      have h2 := h.2
      simp only [cxLen, portWordAt] at h2
      rw [← word_length]
      show (ws.word w.1).length ≤ M
      split at h2 <;> (try simp [WordNode.dualWord] at h2) <;> omega
  | .cap w, h, t, ht, _ => by
      simp only [CExpr.tokens, List.mem_singleton] at ht
      subst ht
      have h1 := h.1
      simp only [cxLen, portWordAt] at h1
      rw [← word_length]
      show (ws.word w.1).length ≤ M
      split at h1 <;> (try simp [WordNode.dualWord] at h1) <;> omega
  | .select _, _, t, ht, h45 => by
      simp only [CExpr.tokens, List.mem_cons, List.mem_map] at ht
      rcases ht with rfl | ⟨a, -, rfl⟩ <;> simp at h45
  | .comp f g, h, t, ht, h45 => by
      simp only [CExpr.tokens, List.mem_append, List.mem_singleton] at ht
      rcases ht with (ht | ht) | rfl
      · exact cBnd_cupTok f h.1 t ht h45
      · exact cBnd_cupTok g h.2 t ht h45
      · simp at h45
  | .tensor f g, h, t, ht, h45 => by
      simp only [CExpr.tokens, List.mem_append, List.mem_singleton] at ht
      rcases ht with (ht | ht) | rfl
      · exact cBnd_cupTok f h.2.2.1 t ht h45
      · exact cBnd_cupTok g h.2.2.2 t ht h45
      · simp at h45

theorem c1LeafTs_mem {ann : List (CToken × ℕ)} {q : ℕ × (CToken × ℕ)} (h : q ∈ c1LeafTs ann) : q.2 ∈ ann := by
  unfold c1LeafTs at h
  obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.mp h
  exact List.mem_of_mem_filter (List.getElem_mem hi)

variable {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W)

set_option maxHeartbeats 4000000 in
/-- **The words of the cups and caps of the local tensors of the family of the disc with seams of the root are
bounded** (the premise of `c1LocTurnsP_eq'`): at a construction (C1) of the family whose local tensor has an expansion
of at most `N` letters on each side, at most `plusBndM N` letters. -/
theorem c1LeafWords_bnd (N : ℕ) :
    ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) →
      ∀ Δ, Record.discAt' 𝐂 (Record.discLeg 𝐂 𝐊 r) 𝐬𝐜 𝐊 r root = some Δ →
        ∀ (t : ℕ) (δ : Disc Letter (SymPlGH.Paper.Section14Composite.Piece 𝐏)) (pos : List Step),
          Δ.family[t]? = some (δ, pos) →
          ∀ (p : Word) (l : Term Letter (SymPlGH.Paper.Section14Composite.Piece 𝐏))
            (b : Body Letter (SymPlGH.Paper.Section14Composite.Piece 𝐏)), δ = .local p (some l) b →
            ∀ {u w : List (Fin (plusRD X 𝐑 𝐞𝐱).letters)} (eΛ : OExpr (plusRD X 𝐑 𝐞𝐱).signature u w) (pΛ : List ℕ),
              CExpr.expandVars (plusX X 𝐑 𝐞𝐱) (𝐂.plusProgram r.program) (flatten 𝐂 r.program l) =
                some (⟨u, w, eΛ⟩, pΛ) → u.length ≤ N → w.length ≤ N →
              ∀ e ∈ c1LeafTs (ecAnn (coLW (wordLens (𝐂.plusProgram r.program))) (flatten 𝐂 r.program l)),
                (e.2.1.1 = 4 ∨ e.2.1.1 = 5) →
                (wordLens (𝐂.plusProgram r.program)).getD e.2.1.2.2.1.1 0 ≤ plusBndM X N := by
  intro x r root hout Δ hΔ t δ pos hfam p l b hδ u w eΛ pΛ hexp hu hw e he h45
  obtain ⟨hv, hshape⟩ := discAt'_valid_shapes X H.concrete hout hΔ
  obtain ⟨hsub, hδv⟩ := Disc.family_sub (plusKinds 𝐂 r.program) Δ hv (δ, pos) (List.mem_of_getElem? hfam)
  subst hδ
  obtain ⟨-, hin, -⟩ := hδv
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
  have hb1 : (cxLen (𝐂.plusProgram r.program) (flatten 𝐂 r.program l)).1 + 2 ≤ plusBndM X N := by
    have h := hu; rw [hlu] at h; unfold plusBndM; exact (Nat.add_le_add_right h 2).trans (by omega)
  have hb2 : (cxLen (𝐂.plusProgram r.program) (flatten 𝐂 r.program l)).2 + 2 ≤ plusBndM X N := by
    have h := hw; rw [hlw] at h; unfold plusBndM; exact (Nat.add_le_add_right h 2).trans (by omega)
  have hbnd := cBnd_inPort hM4 hMc l hin hatoms hids hb1 hb2
  have hmem := c1LeafTs_mem he
  have htok : e.2.1 ∈ (flatten 𝐂 r.program l).tokens := by
    rw [← map_fst_ecAnn (coLW (wordLens (𝐂.plusProgram r.program)))]
    exact List.mem_map_of_mem hmem
  exact cBnd_cupTok _ hbnd _ htok h45

end SymPlGH.Paper.Section14Record

module

public import SymPlGH.Paper.Section14PlusC1LamLeaves
public import SymPlGH.Paper.Section14PlusC1EntryInputs
public import SymPlGH.Paper.Section14PlusPortGrowRun

/-!
# The local tensors of the entries of Rule 1 have bounded arity (Lemma 14.36)

The arity of the expansion of a compressed expression is at most the sum, over its leaves, of the arities of their
expansions, with one label for each composite and juxtaposition (`arity_le_cxAr`). The cups, caps and tables of the
expansion of the datum have arities linear in the lengths of their words. A local tensor in the port of a construction
(C1) of the family of the disc with seams of the root has boundedly many parts (Lemma 14.43, (C1)), each a local tensor
of the discs, a cup or an identity with words of boundedly many letters; so the expansion of the local tensor in the
port of every entry of Rule 1 has arity at most a bound that depends on the datum only (`c1LocalArity_bnd`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH.Evaluation.Odd.Record (Expr)
open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {n : ℕ} {S : CouponSignature n}

theorem arity_readsOn_lam : ∀ w : List (Fin n), Expr.arity (readsOn (S := S) w) = 3 * w.length + 1
  | [] => rfl
  | a :: w => by
      simp only [readsOn, arity_castSource, Expr.arity, arity_readsOn_lam w, List.length_cons]
      omega

theorem arity_wordCup (lo : Letter → Fin n) (lc : ∀ a : Letter, OExpr S [] [lo a, lo (dualLetter a)])
    (hlc : ∀ a, Expr.arity (lc a) = 1) : ∀ w : Word, Expr.arity (wordCup lo lc w) = 6 * w.length + 1
  | [] => rfl
  | a :: w => by
      simp only [wordCup, arity_castTarget, Expr.arity, hlc, arity_wordCup lo lc hlc w, List.length_cons]
      omega

theorem arity_wordCap (lo : Letter → Fin n) (lc : ∀ a : Letter, OExpr S [lo (dualLetter a), lo a] [])
    (hlc : ∀ a, Expr.arity (lc a) = 1) : ∀ w : Word, Expr.arity (wordCap lo lc w) = 6 * w.length + 1
  | [] => rfl
  | a :: w => by
      simp only [wordCap, arity_castSource, Expr.arity, hlc, arity_wordCap lo lc hlc w, List.length_cons]
      omega

theorem arity_readCup (lo : Letter → Fin n) (lc : ∀ a : Letter, OExpr S [] [lo a, lo (dualLetter a)])
    (hlc : ∀ a, Expr.arity (lc a) = 1) (w : Word) : Expr.arity (readCup lo lc w) = 12 * w.length + 3 := by
  simp only [readCup, Expr.arity, arity_wordCup lo lc hlc w, arity_readsOn_lam, List.length_map, List.length_append]
  simp [WordNode.dualWord]
  omega

theorem arity_readCap (lo : Letter → Fin n) (lc : ∀ a : Letter, OExpr S [lo (dualLetter a), lo a] [])
    (hlc : ∀ a, Expr.arity (lc a) = 1) (w : Word) : Expr.arity (readCap lo lc w) = 12 * w.length + 3 := by
  simp only [readCap, Expr.arity, arity_wordCap lo lc hlc w, arity_readsOn_lam, List.length_map, List.length_append]
  simp [WordNode.dualWord]
  omega

end SymPlGH.Record.Direct


namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct

/-- **A word with a code has at most as many letters as the bound of the codes.** -/
theorem spellCode_length (Ls : List Letter) (B : ℕ) {w : Word} (h : (spellCode Ls B w).isSome) : w.length ≤ B := by
  obtain ⟨iw, hiw⟩ := Option.isSome_iff_exists.mp h
  rw [← spellCode_get Ls B hiw, List.length_map]
  exact iw.2

end SymPlGH.Paper.Section14Record

namespace SymPlGH.Paper.Section14Composite

open SymPlGH SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Paper.Section14Record SymPlGH.Evaluation.Odd.Record

open SymPlGH.Record.Direct.CoreProg (wordLens)

section Tokens

variable {n : ℕ} {S : CouponSignature n}

/-- **The number of labels of a compressed expression is at most `12 M + 11` per token**, when the words of its
ports have at most `M` letters. -/
theorem ecAr_le_tokens (ws : WordProgram) (M : ℕ) :
    ∀ c : CExpr S, (∀ q ∈ cPorts c, (portWordAt ws q).length ≤ M) →
      ecAr (coLW (wordLens ws)) c ≤ (12 * M + 11) * c.tokens.length
  | .occ k, _ => by simp [ecAr, ecArT, CExpr.tokens, ecW]
  | .read a, _ => by simp [ecAr, ecArT, CExpr.tokens, ecW]
  | .table l s t, h => by
      have hs := h s (by simp [cPorts])
      have e : ecAr (coLW (wordLens ws)) (.table l s t : CExpr S) = coLW (wordLens ws) (2, l, s, t) := by
        simp [ecAr, ecArT, CExpr.tokens, ecW]
      rw [e, coLW_table_wordLens]; simp only [CExpr.tokens, List.length_singleton]; omega
  | .identity w, _ => by simp [ecAr, ecArT, CExpr.tokens, ecW]
  | .cup w, h => by
      have hs := h w (by simp [cPorts])
      have e : ecAr (coLW (wordLens ws)) (.cup w : CExpr S) = coLW (wordLens ws) (cupTok w) := by
        simp [ecAr, ecArT, CExpr.tokens, ecW]
      rw [e, coLW_cup_wordLens]; simp only [CExpr.tokens, List.length_singleton]; omega
  | .cap w, h => by
      have hs := h w (by simp [cPorts])
      have e : ecAr (coLW (wordLens ws)) (.cap w : CExpr S) = coLW (wordLens ws) (capTok w) := by
        simp [ecAr, ecArT, CExpr.tokens, ecW]
      rw [e, coLW_cap_wordLens]; simp only [CExpr.tokens, List.length_singleton]; omega
  | .select ls, _ => by
      rw [ecAr_select]
      simp only [CExpr.tokens, List.length_cons, List.length_map]
      nlinarith
  | .comp f g, h => by
      have hf := ecAr_le_tokens ws M f (fun q hq => h q (by simp [cPorts, hq]))
      have hg := ecAr_le_tokens ws M g (fun q hq => h q (by simp [cPorts, hq]))
      rw [ecAr_comp]
      simp only [CExpr.tokens, List.length_append, List.length_singleton]
      nlinarith
  | .tensor f g, h => by
      have hf := ecAr_le_tokens ws M f (fun q hq => h q (by simp [cPorts, hq]))
      have hg := ecAr_le_tokens ws M g (fun q hq => h q (by simp [cPorts, hq]))
      rw [ecAr_tensor]
      simp only [CExpr.tokens, List.length_append, List.length_singleton]
      nlinarith

end Tokens

end SymPlGH.Paper.Section14Composite

namespace SymPlGH.Paper.Section14Composite

open SymPlGH SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Paper.Section14Record SymPlGH.Evaluation.Odd.Record

section Pieces

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

theorem lamTok_idPorts : ∀ ps : List (ℕ × Bool), (Cat.idPorts ws ps).tokens.length ≤ 2 * ps.length + 1
  | [] => by simp [PlusCatalogue.idPorts, CExpr.tokens]
  | [p] => by simp [PlusCatalogue.idPorts, CExpr.tokens]
  | p :: q :: ps => by
      have ih := lamTok_idPorts (q :: ps)
      simp only [PlusCatalogue.idPorts, CExpr.tokens, List.length_append, List.length_singleton,
        List.length_cons, List.length_nil] at ih ⊢
      omega

theorem lamTok_cupPorts : ∀ ps : List (ℕ × Bool), (Cat.cupPorts ws ps).tokens.length ≤ 6 * ps.length + 1
  | [] => by simp [PlusCatalogue.cupPorts, CExpr.tokens]
  | [p] => by simp [PlusCatalogue.cupPorts, CExpr.tokens]
  | p :: q :: ps => by
      have ih := lamTok_cupPorts (q :: ps)
      simp only [PlusCatalogue.cupPorts, CExpr.tokens, List.length_append, List.length_singleton,
        List.length_cons, List.length_nil] at ih ⊢
      omega

theorem tokens_leg {lg : ℕ → Letter → CExpr P.R.signature} (hLF : LegForm Cat ws lg) (o : ℕ) (a : Letter) :
    (lg o a).tokens.length ≤ 2 := by
  rcases hLF o a with h | h | h <;> rw [h] <;> simp [CExpr.tokens]

theorem lamTok_readsAt {lg : ℕ → Letter → CExpr P.R.signature} (hLF : LegForm Cat ws lg) :
    ∀ (o : ℕ) (u : Word), (Cat.readsAt ws lg o u).tokens.length ≤ 3 * u.length + 1
  | o, [] => by simp [PlusCatalogue.readsAt, CExpr.tokens]
  | o, a :: u => by
      have ih := lamTok_readsAt hLF (o + 1) u
      have hl := tokens_leg Cat ws hLF o a
      simp only [PlusCatalogue.readsAt, CExpr.tokens, List.length_append, List.length_singleton,
        List.length_cons, List.length_nil] at ih ⊢
      omega

theorem lamTok_wrapOcc {lg : ℕ → Letter → CExpr P.R.signature} (hLF : LegForm Cat ws lg)
    (k : Fin P.R.signature.coupons) (u v : Word) :
    (Cat.wrapOcc ws lg k u v).tokens.length ≤ 3 * (u.length + v.length) + 5 := by
  have h1 := lamTok_readsAt Cat ws hLF 0 u
  have h2 := lamTok_readsAt Cat ws hLF u.length v
  simp only [PlusCatalogue.wrapOcc, CExpr.tokens, List.length_append, List.length_singleton] at h1 h2 ⊢
  omega

/-- **The written-out local tensors of the discs have at most `3 w + 60` tokens**, `w` the letters of their strings. -/
theorem tokens_localShape {a : Piece P} (h : LocalShape Cat ws a) :
    a.expr.tokens.length ≤ 3 * (a.src.length + a.tgt.length) + 60 := by
  cases h with
  | block lg k u v hb =>
      exact (lamTok_wrapOcc Cat ws hb.2.1 k u v).trans (by simp only; omega)
  | top s U lg₀ lg₁ lg₂ k₀ k₁ k₂ h₀ h₁ h₂ =>
      have e₀ := lamTok_wrapOcc Cat ws h₀.2.1 k₀ U [Cat.colourLetter s true, Cat.colourLetter s false]
      have e₁ := lamTok_wrapOcc Cat ws h₁.2.1 k₁ [] [Cat.colourLetter s false]
      have e₂ := lamTok_wrapOcc Cat ws h₂.2.1 k₂ [Cat.colourLetter s true, Cat.colourLetter s false] []
      simp only [List.length_cons, List.length_nil] at e₀ e₁ e₂
      simp only [topPiece, CExpr.tokens, List.length_append, List.length_singleton, List.length_cons,
        List.length_nil]
      omega
  | readCap s k p lg kk hb _ _ =>
      have e₀ := lamTok_wrapOcc Cat ws hb.2.1 kk [Cat.colourLetter s false] (Cat.wl (Cat.readoutWire s k))
      simp only [List.length_cons, List.length_nil] at e₀
      simp only [readCapPiece, readPiece, PlusCatalogue.crossLeft, PlusCatalogue.crossLeftRev,
        PlusCatalogue.crossLeft1, PlusCatalogue.crossProgram, List.reverse_cons, List.reverse_nil,
        List.nil_append, PlusCatalogue.idPorts, CExpr.tokens, List.length_append, List.length_singleton]
      omega
  | dupCup s lg kk hb =>
      have e₀ := lamTok_wrapOcc Cat ws hb.2.1 kk [Cat.colourLetter s false]
        [Cat.colourLetter s false, Cat.colourLetter s false]
      simp only [List.length_cons, List.length_nil] at e₀
      simp only [dupCupPiece, CExpr.tokens, List.length_append, List.length_singleton, List.length_cons,
        List.length_nil]
      omega

/-- **The written-out local tensor in a port has at most `3 w + 61 m` tokens**, `w` the letters of its source and
target and `m` its parts and identities, when its local tensors are local tensors of the discs. -/
theorem tokens_flatten_inPort {l : Term Letter (Piece P)} (hin : InPort (plusKinds Cat ws) l)
    (hs : ∀ a ∈ l.parts, a.kind = .local → LocalShape Cat ws a) :
    (flatten Cat ws l).tokens.length + 1 ≤ 3 * Term.width (plusKinds Cat ws) l + 61 * l.leaves := by
  induction hin with
  | ident w =>
      have h := lamTok_idPorts Cat ws (leafPorts Cat ws w)
      simp only [leafPorts, List.length_map] at h
      simp only [flatten, Term.width, Term.src, Term.tgt, Term.leaves, leafPorts]
      omega
  | cup X =>
      have h := lamTok_cupPorts Cat ws (leafPorts Cat ws X)
      simp only [leafPorts, List.length_map] at h
      simp only [flatten, Term.width, Term.src, Term.tgt, Term.leaves, (plusKinds Cat ws).src_cup,
        (plusKinds Cat ws).tgt_cup, List.length_append, List.length_nil, List.length_reverse, List.length_map]
      change (Cat.cupPorts ws (leafPorts Cat ws X)).tokens.length + 1 ≤ _
      simp only [leafPorts]
      omega
  | atom a ha =>
      have h := tokens_localShape Cat ws (hs a (by simp [Term.parts]) ha)
      simp only [flatten, Term.width, Term.src, Term.tgt, Term.leaves]
      change a.expr.tokens.length + 1 ≤ 3 * (a.src.length + a.tgt.length) + 61 * 1
      omega
  | tensor hf hg ihf ihg =>
      have h1 := ihf (fun a ha => hs a (by simp [Term.parts, ha]))
      have h2 := ihg (fun a ha => hs a (by simp [Term.parts, ha]))
      simp only [flatten, Term.width, Term.src, Term.tgt, Term.leaves, CExpr.tokens, List.length_append,
        List.length_singleton] at h1 h2 ⊢
      omega

end Pieces

end SymPlGH.Paper.Section14Composite

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Paper.StepsDiscs SymPlGH.Paper.Section14Composite
open Matrix SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed SymPlGH.Paper.StepsDirections SymPlGH.Paper.MovingNames
open SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH SymPlGH.Core
open SymPlGH.Paper.Decorations SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.WireSystemRoute
open SymPlGH.Record.Direct.CoreProg (wordLens)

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
local notation "𝐏" => plusDataAt X 𝐑 𝐞𝐱
local notation "𝐬𝐜" => plusSeamCands X
/-- The expansion. -/
local notation "𝐗" => plusX X 𝐑 𝐞𝐱

variable {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W)

/-- **The bound of the arity of the local tensors of the entries of Rule 1**: at most `12 M + 11` labels for each of
at most `3 w + 61 (3 w + 2)` tokens, `w = 2 c1SharedN` and `M = plusBndM (c1SharedN)`. -/
def c1LocalArityB : ℕ :=
  (12 * plusBndM X (c1SharedN X) + 11) * (3 * (2 * c1SharedN X) + 61 * (3 * (2 * c1SharedN X) + 2))

set_option maxHeartbeats 8000000 in
/-- **The spelled strings of the program of an outcome are not empty.** -/
theorem outcome_flatW_ne {x : Input D} {r : Record} {root : ℕ}
    (h : (H.concrete.pieces.run x).outcome = some (r, root)) :
    ∀ p < r.program.length, (concreteCat X).flatW (r.program.word p) ≠ [] := by
  set S := H.concrete
  have hmem : r ∈ (recordRun D (concreteEntrance X Cp) selectMove S.ops x).records := by
    obtain ⟨-, -, h3, -⟩ := S.pieces.run_spec
    exact (h3 x r root h).2.2.2.2.1
  obtain ⟨j, hs⟩ := recordRun_runStateCover S.entrance_spec S.entranceCover S.entranceTgtShape S.moves' S.movesPlus'
    (fun kk => moveSpecTgtShape_shapedOp _ _ _ _ _ _ kk _ (S.movesTgtShape kk)) (movesClose_of_moves S.moves')
    (fun kk => moveSpecRotSides_shapedOp _ _ _ _ _ _ kk _ (S.movesRotSides kk)) x r hmem
  obtain ⟨hI, -, -, -, -, -, -, -, -, nm, Dt, _, _, st, -, -, -, hon, -⟩ := hs.1.1
  intro p hp
  have := Record.flatWord_pos (plusCatalogue_lettersSpelled X) hon hI.wordsNonempty p hp
  rw [(concreteCat X).word_flatAddr r.program p hp] at this
  exact List.ne_nil_of_length_pos this

set_option maxHeartbeats 16000000 in
/-- **The local tensor in the port of every entry of Rule 1 has bounded arity** (Lemma 14.36; Lemma 14.43, (C1)): when
the expressions of every outcome have the shape `ExprsPortShape`, the expansion of the local tensor in the port of
every construction (C1) of the family of the disc with seams of the root has at most `c1LocalArityB` labels. -/
theorem c1LocalArity_of_portShape
    (hPS : ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) → ExprsPortShape r.exprs) :
    ∃ B : ℕ, ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) →
      ∀ tD : PlusDiscText X Cp r, tD.IsRoot' 𝐬𝐜 root →
        ∀ {t : ℕ} {u : Word} {l : Term Letter (SymPlGH.Paper.Section14Composite.Piece 𝐏)}
          {b : Body Letter (SymPlGH.Paper.Section14Composite.Piece 𝐏)} {p : List Step},
          tD.Δ.family[t]? = some (Disc.local u (some l) b, p) →
          ∀ {a b' : List (Fin (plusRD X 𝐑 𝐞𝐱).letters)} {el : Expr (plusRD X 𝐑 𝐞𝐱).signature a b'} {qs : List ℕ},
            CExpr.expandVars 𝐗 (runWs X Cp r) (flatten 𝐂 r.program l) = some (⟨a, b', el⟩, qs) →
            Expr.arity el ≤ B := by
  refine ⟨c1LocalArityB X, fun x r root h tD hΔ t u l b p hfam a b' el qs hl => ?_⟩
  set N := c1SharedN X
  -- the ports of the expansion are short
  obtain ⟨ha, hb⟩ := c1LamPorts_bnd X H (le_max_right (c1ArrN X) _) x r root h tD.Δ hΔ t _ p hfam u l b rfl el qs hl
  -- the source and target of the expansion are those of the local tensor
  obtain ⟨hP, hv, -, hpd, -⟩ := plusRootDisc'_facts X H h hΔ
  have hmem : (Disc.local u (some l) b, p) ∈ tD.Δ.family := List.mem_of_getElem? hfam
  obtain ⟨hsub, hδv⟩ := Disc.family_sub (plusKinds (concreteCat X) r.program) tD.Δ hv _ hmem
  obtain ⟨-, hin, hty, -, -, -⟩ := hδv
  have hsubl : (tD.Δ.term (plusKinds (concreteCat X) r.program)).sub (p ++ [Step.compL]) = some l := by
    rw [Term.sub_append _ _ _ _ hsub]; simp [Disc.term, Term.sub]
  obtain ⟨hu, hw⟩ := expandVars_tgt_eq hP (partsDen_at_sub hpd hsubl) hty hl
  have hwid : Term.width (plusKinds 𝐂 r.program) l ≤ 2 * N := by
    have e1 : a.length = (l.src (plusKinds 𝐂 r.program)).length :=
      (congrArg List.length hu).trans (by exact List.length_map ..)
    have e2 : b'.length = (l.tgt (plusKinds 𝐂 r.program)).length :=
      (congrArg List.length hw).trans (by exact List.length_map ..)
    have h1 : (l.src (plusKinds 𝐂 r.program)).length ≤ N := e1.symm.le.trans (by exact ha)
    have h2 : (l.tgt (plusKinds 𝐂 r.program)).length ≤ N := e2.symm.le.trans (by exact hb)
    unfold Term.width
    omega
  -- the shapes of the parts and the short ports
  obtain ⟨hv', hsh⟩ := discAt'_valid_shapes X H.concrete h hΔ
  obtain ⟨⟨hports, -⟩, -⟩ := plusEntry_narrow_at X r N hv' hsh hfam rfl el qs hl ha hb
  have hpart : ∀ a' ∈ l.parts, a' ∈ (Disc.term (plusKinds 𝐂 r.program) tD.Δ).parts := fun a' ha' =>
    Term.sub_parts _ _ _ hsub a' (by simp [Disc.term, Term.parts, ha'])
  have hloc : ∀ a' ∈ l.parts, a'.kind = .local → LocalShape 𝐂 r.program a' := by
    intro a' ha' hk
    have hm := hpart a' ha'
    rw [← parts_atomsAt (Cat := 𝐂) (ws := r.program) _ 0] at hm
    obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hm
    exact ((hsh.1 q' hq').1 hk).2.2.2
  -- the local tensor has boundedly many parts
  obtain ⟨hcl, -, -, -, hinv, -, -, -, -, -, -⟩ := H.concrete.pieces.outcome_spec h
  have hLams := discAt'_lamsIn (concreteCat X) (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r)
    (recordKit X Cp.tagPeriod) r (plusSeamCands X) (plusSeamWiresExist X r.program) root hΔ
    (fun Δ₀ hΔ₀ => Record.discAt_lamsIn (concreteCat X) (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r)
      (recordKit X Cp.tagPeriod) r (hPS x r root h) hinv.exprsBelow (outcome_flatW_ne X H h) hΔ₀)
  have hLB : LamBound (plusKinds 𝐂 r.program) l :=
    hLams _ (List.mem_map.mpr ⟨_, hmem, rfl⟩) u l b rfl
  unfold LamBound at hLB
  -- the count
  have htok := tokens_flatten_inPort 𝐂 r.program hin hloc
  have har := arity_eq_ecAr (coLW_valid X 𝐑 𝐞𝐱 (runWs X Cp r)) (flatten 𝐂 r.program l) hl
  have hec := ecAr_le_tokens (runWs X Cp r) (plusBndM X N) (flatten 𝐂 r.program l)
    (fun q' hq' => spellCode_length _ _ (hports q' hq'))
  rw [har]
  refine hec.trans (Nat.mul_le_mul_left _ ?_)
  omega

set_option maxHeartbeats 8000000 in
/-- **The local tensor in the port of every entry of Rule 1 has bounded arity** (Lemma 14.36; Lemma 14.43, (C1)): the
expansion of the local tensor in the port of every construction (C1) of the family of the disc with seams of the root
has at most `c1LocalArityB` labels. -/
theorem c1LocalArity_bnd :
    ∃ B : ℕ, ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) →
      ∀ tD : PlusDiscText X Cp r, tD.IsRoot' 𝐬𝐜 root →
        ∀ {t : ℕ} {u : Word} {l : Term Letter (SymPlGH.Paper.Section14Composite.Piece 𝐏)}
          {b : Body Letter (SymPlGH.Paper.Section14Composite.Piece 𝐏)} {p : List Step},
          tD.Δ.family[t]? = some (Disc.local u (some l) b, p) →
          ∀ {a b' : List (Fin (plusRD X 𝐑 𝐞𝐱).letters)} {el : Expr (plusRD X 𝐑 𝐞𝐱).signature a b'} {qs : List ℕ},
            CExpr.expandVars 𝐗 (runWs X Cp r) (flatten 𝐂 r.program l) = some (⟨a, b', el⟩, qs) →
            Expr.arity el ≤ B := by
  obtain ⟨B, hB⟩ := c1LocalArity_of_portShape X H (fun _ _ _ h => H.outcome_portShape h)
  exact ⟨B, hB⟩

end SymPlGH.Paper.Section14Record

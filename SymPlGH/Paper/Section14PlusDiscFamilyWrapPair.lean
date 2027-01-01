module

public import SymPlGH.Paper.Section14PlusDiscFamilyWrapCupPosIds
public import SymPlGH.Paper.Section14RecordPlusRunsMoveRotStep
public import SymPlGH.Paper.Section14RecordPlusRunsLegLengths
public import SymPlGH.Paper.Section14PlusDiscFrontVarsPlus

/-!
# The pairing step of the front relation at a compressed root (Lemma 14.36)

The two lists of runs of a composite in an expanding root have the same width (`compressedSub_comp_width`); at a
closing the two identity strings keep their front coordinates, and only the source letters of the closing need a
witness for the new ones (`frontFeedPair_of_sources`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Paper.Section14Composite

/-- The two lists of runs in any composition of an expanding root have the same width. -/
theorem compressedSub_comp_width {n : ℕ} {S : CouponSignature n} {ws : WordProgram} {X : CompressedExpansion S}
    {c f g : CExpr S} {p : List Step} {E : Σ u v, OExpr S u v} {ps : List ℕ}
    (hp : compressedSub c p = some (.comp f g)) (he : CExpr.expandVars X ws c = some (E, ps)) (o : ℕ) :
    (runTgt ws f o).length = (runSrc ws g (o + leafCount f)).length := by
  induction p generalizing c E ps with
  | nil =>
    simp only [compressedSub, Option.some.injEq] at hp
    subst c
    obtain ⟨u,v,w,e,e',a,b,h₁,h₂,-,-⟩ := expandVars_comp_inv he
    have hf : CExpr.Typed X ws f u v := ⟨e, a, h₁⟩
    have hg : CExpr.Typed X ws g v w := ⟨e', b, h₂⟩
    exact (hf.lengths o).2.trans (hg.lengths _).1.symm
  | cons s p ih =>
    cases s <;> cases c <;> simp only [compressedSub, reduceCtorEq] at hp
    · obtain ⟨_,_,_,_,_,_,_,h,_,_,_⟩ := expandVars_comp_inv he
      exact ih hp h
    · obtain ⟨_,_,_,_,_,_,_,_,h,_,_⟩ := expandVars_comp_inv he
      exact ih hp h
    · obtain ⟨_,_,_,_,_,_,_,_,h,_,_,_⟩ := expandVars_tensor_inv he
      exact ih hp h
    · obtain ⟨_,_,_,_,_,_,_,_,_,h,_,_⟩ := expandVars_tensor_inv he
      exact ih hp h

variable {D : PlusData} (Cat : PlusCatalogue D) (ws : WordProgram) {RT : RecordDatum D.L} {H : Type} [Group H]
  (T : LiftedLetters RT D.R.letters H) {k : ℕ} (code : RT.Perms ↪ Fin k) (act : H → RT.Perms → RT.Perms)
  (inProgram outP : CExpr D.R.signature → H)
  (passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop) (ρ : H) (root : CExpr D.R.signature) (y : List (Fin k))
  (turn : ℕ × ℕ → ℕ → Prop)

set_option quotPrecheck false
set_option hygiene false
local notation "𝔻" => Disc Letter (Section14Composite.Piece D)
local notation "𝕂" => plusKinds Cat ws
local notation "𝕎" => Cat.plusProgram ws
local notation "𝔽" => flatten Cat ws
local notation "𝐞" => FeedsTurn (R₀ := D.R) T code act inProgram outP D.X (𝕎) passes ρ root y turn

/-- The pairing step for a compressed root. The two identity strings carry their old
front coordinates unchanged. Only the source letters of the closing itself need
a local witness for the new coordinates. -/
theorem frontFeedPair_of_sources {E : Σ u v, OExpr D.R.signature u v} {ps : List ℕ}
    {capV : List Step → 𝔻 → List ℕ} {Δ : 𝔻}
    (he : CExpr.expandVars D.X (𝕎) root = some (E, ps))
    (hactOne : ∀ t, act t 1 = 1)
    (hpairs : PlusPairings Cat ws Δ)
    (hmid : ∀ (p : List Step) (d : 𝔻) (L Y R : Word) (a : Section14Composite.Piece D),
      (.pairing d L Y R a, p) ∈ Δ.family →
      compressedSub root p = some (𝔽 ((Disc.pairing d L Y R a).term 𝕂)) →
      Cat.Listed L →
      ((∃ q, a.expr = CExpr.cap q) ∨
        ((∀ q, a.expr ≠ CExpr.cap q) ∧ a.expr = Cat.capPorts ws (Section14Composite.leafPorts Cat ws (WordNode.dualWord Y)) ∧
          Cat.Listed (WordNode.dualWord Y))) →
      let o := compressedBase root p 0 + leafCount (𝔽 (d.term 𝕂)) + leafCount (𝔽 (.ident L))
      let cs := capV p (.pairing d L Y R a)
      (runSrc (𝕎) a.expr o).length = cs.length ∧
        ∀ i x, ((runSrc (𝕎) a.expr o).map Prod.fst)[i]? = some x → 𝐞 x (cs.getD i 0)) :
    FrontFeedPair Cat ws (𝐞) root capV Δ := by
  intro p o d L Y R a fr hm ho hp _ hfr ha
  subst o
  obtain ⟨hlist, -, hshape⟩ := hpairs _ hm d L Y R a rfl
  obtain ⟨hmLen, hmFeed⟩ := hmid p d L Y R a hm hp hlist hshape
  let f := 𝔽 (d.term 𝕂)
  let l := Cat.idPorts ws (Section14Composite.leafPorts Cat ws L)
  let r := Cat.idPorts ws (Section14Composite.leafPorts Cat ws R)
  let g := CExpr.tensor l (.tensor a.expr r)
  let u := compressedBase root p 0
  let v := u + leafCount f
  let w := v + leafCount l
  let A := (runSrc (𝕎) l v).map Prod.fst
  let M := (runSrc (𝕎) a.expr w).map Prod.fst
  let B := (runSrc (𝕎) r (w + leafCount a.expr)).map Prod.fst
  change compressedSub root p = some (.comp f g) at hp
  have hb := (WireBands.root (R₀ := D.R) T code act inProgram outP D.X (𝕎) passes ρ root y).subAt hp
  have hM : M.length = (capV p (.pairing d L Y R a)).length := by
    dsimp only [M]
    rw [List.length_map]
    exact hmLen
  have hA : A.length = L.length := by
    dsimp only [A]
    rw [List.length_map]
    exact capPos_ident_length Cat ws L hlist v
  have hL : A.length ≤ fr.length := by
    change fr.length = (L ++ R).length at hfr
    rw [hA, hfr, List.length_append]
    exact Nat.le_add_right _ _
  have hcap : OccFree a.expr = true ∧ runTgt (𝕎) a.expr w = [] := by
    rcases hshape with ⟨q,hq⟩ | ⟨-,hq,-⟩
    · rw [hq]
      exact ⟨rfl, rfl⟩
    · rw [hq]
      exact ⟨rotPos_capFree Cat ws _, runTgt_capPorts Cat ws _ _⟩
  have hfree : OccFree g = true := by
    simp only [g, l, r, OccFree, rotPos_idFree, hcap.1, Bool.and_self]
  have hs : (runSrc (𝕎) g v).map Prod.fst = A ++ (M ++ B) := by
    simp only [g, A, B, M, runSrc, List.map_append, w]
  have ht : (runTgt (𝕎) g v).map Prod.fst = A ++ B := by
    change ((runTgt (𝕎) l v ++ (runTgt (𝕎) a.expr w ++ runTgt (𝕎) r (w + leafCount a.expr))).map Prod.fst) = _
    simp only [hcap.2, List.nil_append, List.map_append, A, B, l, r, rotPos_ends]
  have ht' := hb.insert (turn := 𝐞) hactOne hfree hs ht (compressedSub_comp_width hp he u)
    hL hM hmFeed (fun i x hi => ⟨x, WireMove.refl x, ha i x hi⟩)
  rw [hA] at ht'
  intro i x hi
  obtain ⟨z, hx, hz⟩ := ht' i x hi
  exact hz.before hx


end SymPlGH.Paper.Section14Record

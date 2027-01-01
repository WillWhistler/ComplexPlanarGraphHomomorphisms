module

public import SymPlGH.Paper.Section14RecordMoveClearVertexHubState

/-!
# The normal form of the vertex with its marks dropped (proof of Theorem 14.10, `Clearing`)

At the vertex `⟨x, ds, T⟩` of `HubClear`: the letters of the sides of the strips of `T` (`CTree.sideLetters_of`),
the legs of the chains distinct (`HubClear.chainLegs_nodup`), and the normal form of `T` with its marks dropped, with
the values (`HubClear.dropRes`, read at the root by `DropRes.top`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked
open SymPlGH.Decision.Even (PlaneMaps)

variable {Dt : Type} [Fintype Dt] [DecidableEq Dt]

mutual
/-- **The letters of the sides of the strips of a well-formed tree** whose word is the word of its legs. -/
theorem CTree.sideLetters_of (K : StrandKit) (letters : List ℕ) (L : ℕ → Letter) :
    ∀ t : CTree, t.WF K letters → t.word K = t.legs.map L → t.SideLetters L
  | .copy cs, hw, h => CForest.sideLetters_of K letters L cs hw h
  | .strip W a b c, hw, h => by
    simp only [CTree.word, CTree.legs] at h
    have hl : a.length = (WordNode.dualWord W).length := by rw [hw.1, dualWord_eq_map_flip]; simp
    obtain ⟨s₁, s₂⟩ := map_split_sb L hl h
    obtain ⟨s₃, s₄⟩ := map_split_sb L (LegsOneEach.length K c (LegsOneEach.of_WF K letters c hw.2.2.2)) s₂
    exact ⟨s₁.symm, s₄.symm, CTree.sideLetters_of K letters L c hw.2.2.2 s₃⟩
  | .decoder _ _, _, _ => trivial
  | .leaf _, _, _ => trivial

theorem CForest.sideLetters_of (K : StrandKit) (letters : List ℕ) (L : ℕ → Letter) :
    ∀ cs : CForest, cs.WF K letters → cs.word K = cs.legs.map L → cs.SideLetters L
  | .nil, _, _ => trivial
  | .cons t rest, hw, h => by
    simp only [CForest.word, CForest.legs] at h
    obtain ⟨s₁, s₂⟩ := map_split_sb L (LegsOneEach.length K t (LegsOneEach.of_WF K letters t hw.1)) h
    exact ⟨CTree.sideLetters_of K letters L t hw.1 s₁, CForest.sideLetters_of K letters L rest hw.2 s₂⟩
end

/-- **The result of dropping the marks at the root**: no stack, so no renamed side of a stack. -/
theorem DropRes.top {L : ℕ → Letter} {rng : ℕ → ℕ} {X₀ : CTree} {ch : List CTree}
    {cu : List (Word × List ℕ × List ℕ)} (h : DropRes L rng [] X₀ ch cu) :
    ∃ (cu₁ M M' cu₂ : List (Word × List ℕ × List ℕ)) (Ax Bx Bn : List ℕ),
      (∀ n ∈ Ax, n ∈ X₀.legs) ∧ Ax.length = Bx.length ∧ Ax.Nodup ∧
      Pushes [] (X₀.mapLegs (renameLegs Ax Bx)) (ch.filter fun c => !c.isMarkChain) (cu₁ ++ M' ++ cu₂) ∧
      cu = cu₁ ++ M ++ cu₂ ∧ DropV L rng ch M M' Ax Bx Bn ∧
      (∀ n ∈ ghostLegs ch, n ∈ X₀.legs → n ∈ Ax) ∧ (∀ n ∈ ghostLegs ch, n ∈ X₀.legs ++ cupLegs cu) ∧
      (∀ n ∈ Bx ++ Bn, n ∈ cupLegs M) ∧ (∀ n ∈ cupLegs M', n ∈ cupLegs M) ∧
      (∀ y ∈ M, (∃ n ∈ y.2.1 ++ y.2.2, n ∈ ghostLegs ch) ∨ (y.2.1 = [] ∧ y.2.2 = [])) ∧
      (∀ n ∈ cupLegs M, n ∉ ghostLegs ch → n ∈ Bx ++ Bn ∨ n ∈ cupLegs M') ∧ (∀ n ∈ Bn, n ∈ cupLegs M') := by
  obtain ⟨ps', c₁, M, M', c₂, As, Bs, Ax, Bx, Bn, hq, -, hAx, hlx, hAxnd, hP, hcu, hV, -, hgx, hgl, hBc, hM', hMg, hMn, hBn⟩ := h
  have hgl' : ∀ n ∈ ghostLegs ch, n ∈ X₀.legs ++ cupLegs cu := fun n hn => by
    have := hgl n hn
    simpa [nearFlat, farFlat] using this
  rcases hq with ⟨rfl, rfl, rfl⟩ | ⟨N, hN, rfl, rfl, rfl, -⟩ | ⟨F, hF, rfl, rfl, rfl, -⟩
  · exact ⟨c₁, M, M', c₂, Ax, Bx, Bn, hAx, hlx, hAxnd, hP, hcu, hV, hgx, hgl', hBc, hM', hMg, hMn, hBn⟩
  · cases hN
    exact ⟨c₁, M, M', c₂, Ax, Bx, Bn, hAx, hlx, hAxnd, hP, hcu, hV, hgx, hgl', hBc, hM', hMg, hMn, hBn⟩
  · cases hF
    exact ⟨c₁, M, M', c₂, Ax, Bx, Bn, hAx, hlx, hAxnd, hP, hcu, hV, hgx, hgl', hBc, hM', hMg, hMn, hBn⟩

namespace HubClear

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {X : OState Dt} {x : Dt} {ds : List Dt} {T : CTree} {blk : StripStack → List ℕ → List (List ℕ × List ℕ)}
  {gs rest : List CTree} (P : HubClear Kt letters decs PM X x ds T blk gs rest)
include P

theorem chainLegs_nodup : ((gs ++ rest).flatMap CTree.legs).Nodup := by
  have h := P.invY.legs_obj.nodup_iff.mpr P.invY.legs_nodup
  unfold OState.objLegs at h
  have h₁ := (List.nodup_append.mp (List.nodup_append.mp h).1).1
  rw [P.vertsY, List.flatMap_append, List.flatMap_cons] at h₁
  have h₂ := (List.nodup_append.mp (List.nodup_append.mp h₁).2.1).1
  simpa [CTree.legs, CForest.legs_ofList] using h₂

theorem dropNd : DropNd [] T (T.pushNF blk [] []).2 := by
  unfold DropNd
  have hp := pushes_legs P.data.1
  rw [P.parts] at hp
  simp only [nearFlat, farFlat, List.map_nil, List.reverse_nil, List.flatten_nil, List.nil_append,
    List.append_nil] at hp ⊢
  exact hp.nodup_iff.mp P.chainLegs_nodup

theorem sideLetters : T.SideLetters X.ltr :=
  CTree.sideLetters_of _ letters X.ltr T (P.inv.tree_ok _ P.mem).1 (P.inv.tree_ok _ P.mem).2.1

/-- **The normal form of the tree with its marks dropped, with the values.** -/
theorem dropRes : DropRes X.ltr (fun n => Kt.dim (X.ltr n).1) [] T.dropMarks (gs ++ rest) (T.pushNF blk [] []).2 := by
  have h := pushes_dropMarks_V X.ltr Kt.dim P.pair P.data.1 P.dropNd (fun y hy => by cases hy) P.data.2.1
    P.sideLetters
  rwa [P.parts] at h

end HubClear

end SymPlGH.Paper.Section14Record

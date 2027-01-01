module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandPaintFrontier
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleTree

/-!
# The crossing nodes of the tree of a detached node are in the catalogue (Section 14.10, Lemma 14.47; proof
of Lemma 14.23)

The tree of a detached node of `D⁺` reads one letter (`inLen_treeMap`), and every crossing node on its frontier crosses
the colour wire with the dual of a port of the program, `Yd` being the dual of `Y` (`crossOK_treeMap`), when the tree is
well placed (`TreeOK`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section CrossOK

variable {Q : PlusData} (Cat : PlusCatalogue Q) (ws₀ : WordProgram) {H : Type} [Group H]
  {outP : CExpr Q.R.signature → H} (s : Bool)

/-- **The words of the crossings of the colour wire with a port of the program have one letter more than the port.** -/
theorem catAddr_length {q : ℕ} (hq : q < Cat.n1 ws₀) (b s' c after : Bool) :
    (portWordAt (Cat.plusProgram ws₀) (Cat.catAddr ws₀ q b s' c after, false)).length =
      (portWordAt (Cat.plusProgram ws₀) (q, b)).length + 1 := by
  have hpw := PlusCatalogue.word_portNode Cat ws₀ q hq b
  simp only [portWordAt, Bool.false_eq_true, ↓reduceIte, Cat.word_catAddr ws₀ q hq, hpw]
  split <;> simp

variable (leg : ℕ → ℕ → ℕ → Letter → CExpr Q.R.signature)
  (hleg1 : ∀ i j o a, a ∈ Cat.letters → inLen (Cat.plusProgram ws₀) (leg i j o a) = 1)

include hleg1 in
theorem inLen_occAt_colour {i j : ℕ} {k : Option (Fin Q.R.signature.coupons)} {v : Word} {e : CExpr Q.R.signature}
    (he : Cat.occAt ws₀ leg i j k [Cat.colourLetter s false] v = some e) : inLen (Cat.plusProgram ws₀) e = 1 := by
  unfold PlusCatalogue.occAt at he
  obtain ⟨kk, -, rfl⟩ := Option.map_eq_some_iff.mp he
  simp [PlusCatalogue.wrapOcc, PlusCatalogue.readsAt, inLen, hleg1 i j 0 _ (Cat.colourLetter_mem s false),
    portWordAt, Cat.word_emptyAddr ws₀]

theorem inLen_crossNodeC {Y Yd : ℕ × Bool} {cj : CExpr Q.R.signature} :
    inLen (Cat.plusProgram ws₀) (Cat.crossNodeC ws₀ s Y Yd cj) = 1 := by
  simp [PlusCatalogue.crossNodeC, inLen, colourPort_length (Cat := Cat) (ws := ws₀) (Cat.colourLetter_mem s false)]

include hleg1 in
theorem inLen_readoutMap (i k : ℕ) : ∀ (dd p j : ℕ) (e : CExpr Q.R.signature),
    Cat.readoutMap ws₀ leg i s k dd p j = some e → inLen (Cat.plusProgram ws₀) e = 1
  | 0, p, j, e, he => by
      simp only [PlusCatalogue.readoutMap, PlusCatalogue.occSelAt] at he
      exact inLen_occAt_colour Cat ws₀ s leg hleg1 he
  | dd + 1, p, j, e, he => by
      cases hsp : readoutSplit ws₀ p with
      | none => simp [PlusCatalogue.readoutMap, hsp] at he
      | some xz =>
          obtain ⟨x, z⟩ := xz
          rw [readoutMap_succ Cat ws₀ leg i s k dd p j hsp] at he
          obtain ⟨inner, -, rfl⟩ := Option.map_eq_some_iff.mp he
          exact inLen_crossNodeC Cat ws₀ s

include hleg1 in
mutual
/-- **The tree of a detached node reads one letter.** -/
theorem inLen_treeMap (i : ℕ) : ∀ (t : RTree) (j : ℕ) (tm : CExpr Q.R.signature) (j' : ℕ),
    Cat.treeMap ws₀ leg i s t j = some (tm, j') → inLen (Cat.plusProgram ws₀) tm = 1
  | .equality cs, j, tm, j', h => by
      rw [PlusCatalogue.treeMap] at h
      exact inLen_forestMap i cs j tm j' h
  | .crossing key p inv c, j, tm, j', h => by
      rw [treeMap_crossing] at h
      obtain ⟨cj, -, he⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, -⟩ := he
      exact inLen_crossNodeC Cat ws₀ s
  | .readout _ k p dd, j, tm, j', h => by
      rw [PlusCatalogue.treeMap] at h
      obtain ⟨e, he, he'⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at he'
      obtain ⟨rfl, -⟩ := he'
      exact inLen_readoutMap Cat ws₀ s leg hleg1 i k dd p j e he
  | .corner _, j, tm, j', h => by
      rw [PlusCatalogue.treeMap] at h
      cases h

/-- **The further legs of an equality tensor read one letter.** -/
theorem inLen_forestMap (i : ℕ) : ∀ (cs : RForest) (j : ℕ) (tm : CExpr Q.R.signature) (j' : ℕ),
    Cat.forestMap ws₀ leg i s cs j = some (tm, j') → inLen (Cat.plusProgram ws₀) tm = 1
  | .nil, j, tm, j', h => by
      rw [PlusCatalogue.forestMap] at h
      cases h
  | .cons t .nil, j, tm, j', h => by
      rw [PlusCatalogue.forestMap] at h
      exact inLen_treeMap i t j tm j' h
  | .cons t (.cons t' rest), j, tm, j', h => by
      simp only [PlusCatalogue.forestMap] at h
      obtain ⟨dup, hdup, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨tj, -, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨rj, -, h⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      simp only [inLen]
      exact inLen_occAt_colour Cat ws₀ s leg hleg1 hdup
end

/-- **A crossing node whose subtree has its crossing nodes in the catalogue has its crossing nodes in the
catalogue**, when it crosses the colour wire with the dual of a port of the program. -/
theorem crossOK_crossNodeC {q : ℕ} (hq : q < Cat.n1 ws₀) (b : Bool) {cj : CExpr Q.R.signature}
    (hin : inLen (Cat.plusProgram ws₀) cj = 1)
    (hcj : ∀ ρ, CrossOK Cat ws₀ outP (Cat.plusProgram ws₀) s cj ρ) (ρ : H) :
    CrossOK Cat ws₀ outP (Cat.plusProgram ws₀) s (Cat.crossNodeC ws₀ s (q, b) (q, !b) cj) ρ := by
  intro Y' Yd' cj' oc ic vbc ρc p h
  unfold PlusCatalogue.crossNodeC at h
  rcases h.inv_comp with ⟨e, rfl⟩ | ⟨o₁, i₁, vb₁, -, h₁⟩
  · have e' : Cat.crossNodeC ws₀ s Y' Yd' cj' = Cat.crossNodeC ws₀ s (q, b) (q, !b) cj := e
    simp only [PlusCatalogue.crossNodeC, CExpr.comp.injEq, CExpr.tensor.injEq, CExpr.identity.injEq,
      CExpr.cup.injEq] at e'
    obtain ⟨⟨-, rfl⟩, ⟨-, rfl⟩, -, rfl, -⟩ := e'
    exact ⟨by rw [catAddr_length Cat ws₀ hq, length_portWordAt_flip], by rw [catAddr_length Cat ws₀ hq,
      length_portWordAt_flip], by simp, hin⟩
  · rcases h₁.inv_comp with ⟨e, -⟩ | ⟨o₂, i₂, vb₂, -, h₂⟩
    · exact absurd e (crossNodeC_ne_tensorLeft (fun w w' e' => by
        simp only [PlusCatalogue.crossRight, CExpr.tensor.injEq] at e'
        exact absurd e'.1 (by intro h; cases h)))
    · rcases h₂.inv_tensor with ⟨e, -⟩ | ⟨p₁, h₃⟩ | ⟨o₃, i₃, vb₃, p₃, -, h₃⟩
      · exact absurd e (fun h => by simp [PlusCatalogue.crossNodeC] at h)
      · have := h₃.inv_leaf ⟨fun _ _ e => (by cases e), fun _ _ e => (by cases e)⟩
        exact absurd this (fun h => by simp [PlusCatalogue.crossNodeC] at h)
      · rcases h₃.inv_tensor with ⟨e, -⟩ | ⟨p₄, h₄⟩ | ⟨o₄, i₄, vb₄, p₄, -, h₄⟩
        · exact absurd e (fun h => by simp [PlusCatalogue.crossNodeC] at h)
        · exact hcj _ Y' Yd' cj' _ _ _ ρc _ h₄
        · have := h₄.inv_leaf ⟨fun _ _ e => (by cases e), fun _ _ e => (by cases e)⟩
          exact absurd this (fun h => by simp [PlusCatalogue.crossNodeC] at h)

/-- **A local tensor with its legs has no crossing node on its frontier.** -/
theorem crossOK_wrapOcc (lg : ℕ → Letter → CExpr Q.R.signature)
    (hleaf : ∀ o a, (∀ f g, lg o a ≠ .comp f g) ∧ ∀ f g, lg o a ≠ .tensor f g)
    (k : Fin Q.R.signature.coupons) (u v : Word) (ρ : H) :
    CrossOK Cat ws₀ outP (Cat.plusProgram ws₀) s (Cat.wrapOcc ws₀ lg k u v) ρ := by
  intro Y Yd cj oc ic vbc ρc p h
  exfalso
  unfold PlusCatalogue.wrapOcc at h
  rcases h.inv_comp with ⟨e, -⟩ | ⟨o₁, i₁, vb₁, -, h₁⟩
  · refine crossNodeC_ne_tensorLeft (fun w w' e' => ?_) e
    cases u with
    | nil => simp [PlusCatalogue.readsAt] at e'
    | cons a rest =>
        simp only [PlusCatalogue.readsAt, CExpr.tensor.injEq] at e'
        cases rest <;> simp [PlusCatalogue.readsAt] at e'
  · rcases h₁.inv_comp with ⟨e, -⟩ | ⟨o₂, i₂, vb₂, -, h₂⟩
    · exact crossNodeC_ne_tensorLeft (fun w w' e' => by cases e') e
    · exact not_crossNodeC_of_legs lg hleaf v u.length h₂ _ _ rfl

variable (hleaf : ∀ i j o a, (∀ f g, leg i j o a ≠ .comp f g) ∧ ∀ f g, leg i j o a ≠ .tensor f g)

include hleg1 hleaf in
theorem crossOK_readoutMap (i k : ℕ) : ∀ (dd p j : ℕ) (e : CExpr Q.R.signature),
    Cat.readoutMap ws₀ leg i s k dd p j = some e → MapReadoutOK Cat ws₀ s k dd p →
      ∀ ρ, CrossOK Cat ws₀ outP (Cat.plusProgram ws₀) s e ρ
  | 0, p, j, e, he, _, ρ => by
      simp only [PlusCatalogue.readoutMap, PlusCatalogue.occSelAt] at he
      unfold PlusCatalogue.occAt at he
      obtain ⟨kk, -, rfl⟩ := Option.map_eq_some_iff.mp he
      exact crossOK_wrapOcc Cat ws₀ s (leg i j) (hleaf i j) kk _ _ ρ
  | dd + 1, p, j, e, he, hok, ρ => by
      obtain ⟨x, z, hxz, hx, hok'⟩ := hok
      rw [readoutMap_succ Cat ws₀ leg i s k dd p j hxz] at he
      obtain ⟨inner, hinner, rfl⟩ := Option.map_eq_some_iff.mp he
      exact crossOK_crossNodeC Cat ws₀ s (flatAddr_lt_n1' hx) true
        (inLen_readoutMap Cat ws₀ s leg hleg1 i k dd z j inner hinner)
        (crossOK_readoutMap i k dd z j inner hinner hok') ρ

include hleg1 hleaf in
mutual
/-- **The crossing nodes of the tree of a well placed detached node are in the catalogue.** -/
theorem crossOK_treeMap (i : ℕ) : ∀ (t : RTree) (j : ℕ) (tm : CExpr Q.R.signature) (j' : ℕ),
    Cat.treeMap ws₀ leg i s t j = some (tm, j') → TreeOK Cat ws₀ s t →
      ∀ ρ, CrossOK Cat ws₀ outP (Cat.plusProgram ws₀) s tm ρ
  | .equality cs, j, tm, j', h, hok, ρ => by
      rw [PlusCatalogue.treeMap] at h
      exact crossOK_forestMap i cs j tm j' h hok ρ
  | .crossing key p inv c, j, tm, j', h, hok, ρ => by
      obtain ⟨hp, hok'⟩ := hok
      rw [treeMap_crossing] at h
      obtain ⟨cj, hcj, he⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, -⟩ := he
      have := crossOK_crossNodeC Cat ws₀ s (outP := outP) (flatAddr_lt_n1' hp) (!inv)
        (inLen_treeMap Cat ws₀ s leg hleg1 i c j cj.1 cj.2 hcj) (crossOK_treeMap i c j cj.1 cj.2 hcj hok') ρ
      simpa using this
  | .readout _ k p dd, j, tm, j', h, hok, ρ => by
      rw [PlusCatalogue.treeMap] at h
      obtain ⟨e, he, he'⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at he'
      obtain ⟨rfl, -⟩ := he'
      exact crossOK_readoutMap Cat ws₀ s leg hleg1 hleaf i k dd p j e he hok ρ
  | .corner _, j, tm, j', h, _, _ => by
      rw [PlusCatalogue.treeMap] at h
      cases h

/-- **The crossing nodes of the further legs of a well placed equality tensor are in the catalogue.** -/
theorem crossOK_forestMap (i : ℕ) : ∀ (cs : RForest) (j : ℕ) (tm : CExpr Q.R.signature) (j' : ℕ),
    Cat.forestMap ws₀ leg i s cs j = some (tm, j') → ForestOK Cat ws₀ s cs →
      ∀ ρ, CrossOK Cat ws₀ outP (Cat.plusProgram ws₀) s tm ρ
  | .nil, j, tm, j', h, _, _ => by
      rw [PlusCatalogue.forestMap] at h
      cases h
  | .cons t .nil, j, tm, j', h, hok, ρ => by
      rw [PlusCatalogue.forestMap] at h
      exact crossOK_treeMap i t j tm j' h hok.1 ρ
  | .cons t (.cons t' rest), j, tm, j', h, hok, ρ => by
      simp only [PlusCatalogue.forestMap] at h
      obtain ⟨dup, hdup, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨tj, htj, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨rj, hrj, h⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      unfold PlusCatalogue.occAt at hdup
      obtain ⟨kk, -, rfl⟩ := Option.map_eq_some_iff.mp hdup
      intro Y Yd cj oc ic vbc ρc p hc
      rcases hc.inv_comp with ⟨e, -⟩ | ⟨o₁, i₁, vb₁, -, h₁⟩
      · exact absurd e (crossNodeC_ne_tensorLeft (fun w w' e' => by unfold PlusCatalogue.wrapOcc at e'; cases e'))
      · rcases h₁.inv_tensor with ⟨e, -⟩ | ⟨p₁, h₂⟩ | ⟨o₂, i₂, vb₂, p₂, -, h₂⟩
        · exact absurd e (fun h => by simp [PlusCatalogue.crossNodeC] at h)
        · exact crossOK_forestMap i (.cons t' rest) tj.2 rj.1 rj.2 hrj hok.2 _ Y Yd cj _ _ _ ρc _ h₂
        · exact crossOK_treeMap i t (j + 1) tj.1 tj.2 htj hok.1 _ Y Yd cj _ _ _ ρc _ h₂
end

end CrossOK

end SymPlGH.Paper.Section14Record

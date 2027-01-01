module

public import SymPlGH.Paper.Section14PlusC1ArrCanonSeam
public import SymPlGH.Paper.Section14CompositeRotationDiscSeamPorts
public import SymPlGH.Paper.Section14PlusC1SeamKeys

/-!
# The shortened arrangement codes of the keys of Rule 1 are bounded (Lemma 14.36; Section 14.10, 'A port is bounded')

A port is bounded, and the constructions (C1) of the family of the disc of the root have boundedly many discs and legs,
each leg of boundedly many letters (`Record.CompositeLemma`, fields `ports` and `bodies`). A disc with seams inserted
has the same constructions, or a construction of a single disc at a seam (`SeamRel2.local_cases`), with ports at most
one letter longer (`SeamRel2.port_le`); and a shortened front has fewer letters than the permutations of the class
variants (`frontCanon_length_lt`). So the shortened arrangement code of every key of Rule 1 of the list at the root with
seams has at most `c1ArrDn` items, with words of at most `c1ArrN` letters (`c1ArrCanon_bnd`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Paper.Section14Composite
open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.Evaluation.Odd.Record SymPlGH.NativeOwner
  SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Section14RecordKit

/-! ## The discs of a family -/

section Fam

variable {W A : Type}

theorem fam_fst_local (p : List W) (lam : Option (Term W A)) (b : Body W A) :
    (Disc.local p lam b).family.map Prod.fst = Disc.local p lam b :: b.family.map Prod.fst := by
  cases lam <;> simp [Disc.family, List.map_map, Function.comp_def]

theorem fam_fst_wrap (p X : List W) (chi : Term W A) (d : Disc W A) :
    (Disc.wrap p X chi d).family.map Prod.fst = Disc.wrap p X chi d :: d.family.map Prod.fst := by
  simp [Disc.family, List.map_map, Function.comp_def]

theorem fam_fst_pairing (d : Disc W A) (L Y R : List W) (pp : A) :
    (Disc.pairing d L Y R pp).family.map Prod.fst = Disc.pairing d L Y R pp :: d.family.map Prod.fst := by
  simp [Disc.family, List.map_map, Function.comp_def]

theorem fam_fst_bendFront (q : List W) (d : Disc W A) (X : List W) :
    (Disc.bendFront q d X).family.map Prod.fst = Disc.bendFront q d X :: d.family.map Prod.fst := by
  simp [Disc.family, List.map_map, Function.comp_def]

theorem fam_fst_disc (d : Disc W A) (r : Body W A) :
    (Body.disc d r).family.map Prod.fst = d.family.map Prod.fst ++ r.family.map Prod.fst := by
  simp [Body.family, List.map_map, Function.comp_def]

theorem fam_fst_leg (w : List W) (r : Body W A) :
    (Body.leg w r).family.map Prod.fst = r.family.map Prod.fst := by
  simp [Body.family, List.map_map, Function.comp_def]

theorem self_mem_fam_fst (d : Disc W A) : d ∈ d.family.map Prod.fst :=
  List.mem_map.mpr ⟨_, Disc.self_mem_family d, rfl⟩

mutual
/-- **The family of a disc of the family of a disc lies in the family.** -/
theorem Disc.fam_closed : ∀ (D : Disc W A) (x : Disc W A), x ∈ D.family.map Prod.fst →
    ∀ y ∈ x.family.map Prod.fst, y ∈ D.family.map Prod.fst
  | .local p lam b, x, hx, y, hy => by
      rw [fam_fst_local] at hx ⊢
      rcases List.mem_cons.mp hx with rfl | hx
      · rwa [fam_fst_local] at hy
      · exact List.mem_cons_of_mem _ (Body.fam_closed b x hx y hy)
  | .wrap p X chi d, x, hx, y, hy => by
      rw [fam_fst_wrap] at hx ⊢
      rcases List.mem_cons.mp hx with rfl | hx
      · rwa [fam_fst_wrap] at hy
      · exact List.mem_cons_of_mem _ (Disc.fam_closed d x hx y hy)
  | .bend X, x, hx, y, hy => by
      simp only [Disc.family, List.map_cons, List.map_nil, List.mem_singleton] at hx ⊢
      subst hx
      simpa [Disc.family] using hy
  | .pairing d L Y R pp, x, hx, y, hy => by
      rw [fam_fst_pairing] at hx ⊢
      rcases List.mem_cons.mp hx with rfl | hx
      · rwa [fam_fst_pairing] at hy
      · exact List.mem_cons_of_mem _ (Disc.fam_closed d x hx y hy)
  | .bendFront q d X, x, hx, y, hy => by
      rw [fam_fst_bendFront] at hx ⊢
      rcases List.mem_cons.mp hx with rfl | hx
      · rwa [fam_fst_bendFront] at hy
      · exact List.mem_cons_of_mem _ (Disc.fam_closed d x hx y hy)

/-- **The family of a disc of the family of a construction (C1) lies in the family.** -/
theorem Body.fam_closed : ∀ (b : Body W A) (x : Disc W A), x ∈ b.family.map Prod.fst →
    ∀ y ∈ x.family.map Prod.fst, y ∈ b.family.map Prod.fst
  | .nil, x, hx, _, _ => by simp [Body.family] at hx
  | .disc d r, x, hx, y, hy => by
      rw [fam_fst_disc] at hx ⊢
      rcases List.mem_append.mp hx with hx | hx
      · exact List.mem_append_left _ (Disc.fam_closed d x hx y hy)
      · exact List.mem_append_right _ (Body.fam_closed r x hx y hy)
  | .leg w r, x, hx, y, hy => by
      rw [fam_fst_leg] at hx ⊢
      exact Body.fam_closed r x hx y hy
end

end Fam

/-! ## The constructions (C1) of a disc with seams -/

section Seam

variable {W A : Type} {K : Kinds W A} {Q₂ : Term W A → Term W A → Prop}

mutual
/-- **A construction (C1) of the family of a disc with seams is a construction of the family of the disc, with seams
inserted, or a construction of a single disc at a seam.** -/
theorem SeamRel2.local_cases : ∀ {d' d : Disc W A}, SeamRel2 K Q₂ d' d →
    ∀ (p : List W) (lam : Option (Term W A)) (b' : Body W A), Disc.local p lam b' ∈ d'.family.map Prod.fst →
      (∃ b, Disc.local p lam b ∈ d.family.map Prod.fst ∧ BodyRel2 K Q₂ b' b) ∨ ∃ d₁, b' = .disc d₁ .nil
  | _, _, .local p₀ lam₀ (b' := b₀') (b := b₀) hb, p, lam, b', h => by
      rw [fam_fst_local] at h
      rcases List.mem_cons.mp h with h | h
      · cases h
        exact Or.inl ⟨b₀, self_mem_fam_fst _, hb⟩
      · rcases BodyRel2.local_cases hb p lam b' h with ⟨b, hm, hr⟩ | h2
        · exact Or.inl ⟨b, by rw [fam_fst_local]; exact List.mem_cons_of_mem _ hm, hr⟩
        · exact Or.inr h2
  | _, _, .wrap p₀ X chi hd, p, lam, b', h => by
      rw [fam_fst_wrap] at h
      rcases List.mem_cons.mp h with h | h
      · cases h
      · rcases SeamRel2.local_cases hd p lam b' h with ⟨b, hm, hr⟩ | h2
        · exact Or.inl ⟨b, by rw [fam_fst_wrap]; exact List.mem_cons_of_mem _ hm, hr⟩
        · exact Or.inr h2
  | _, _, .bend X, p, lam, b', h => by
      simp [Disc.family] at h
  | _, _, .pairing L Y R pp hd, p, lam, b', h => by
      rw [fam_fst_pairing] at h
      rcases List.mem_cons.mp h with h | h
      · cases h
      · rcases SeamRel2.local_cases hd p lam b' h with ⟨b, hm, hr⟩ | h2
        · exact Or.inl ⟨b, by rw [fam_fst_pairing]; exact List.mem_cons_of_mem _ hm, hr⟩
        · exact Or.inr h2
  | _, _, .bendFront q X hd, p, lam, b', h => by
      rw [fam_fst_bendFront] at h
      rcases List.mem_cons.mp h with h | h
      · cases h
      · rcases SeamRel2.local_cases hd p lam b' h with ⟨b, hm, hr⟩ | h2
        · exact Or.inl ⟨b, by rw [fam_fst_bendFront]; exact List.mem_cons_of_mem _ hm, hr⟩
        · exact Or.inr h2
  | _, _, .seam p₀ p₁ l₁ l₂ hd _ _, p, lam, b', h => by
      rw [fam_fst_local, fam_fst_disc, fam_fst_local, fam_fst_disc] at h
      simp only [Body.family, List.map_nil, List.append_nil, List.mem_cons] at h
      rcases h with h | h | h
      · cases h; exact Or.inr ⟨_, rfl⟩
      · cases h; exact Or.inr ⟨_, rfl⟩
      · exact SeamRel2.local_cases hd p lam b' h

/-- The constructions (C1) of the family of the discs of a construction with seams (`SeamRel2.local_cases`). -/
theorem BodyRel2.local_cases : ∀ {b' b : Body W A}, BodyRel2 K Q₂ b' b →
    ∀ (p : List W) (lam : Option (Term W A)) (b₁' : Body W A), Disc.local p lam b₁' ∈ b'.family.map Prod.fst →
      (∃ b₁, Disc.local p lam b₁ ∈ b.family.map Prod.fst ∧ BodyRel2 K Q₂ b₁' b₁) ∨ ∃ d₁, b₁' = .disc d₁ .nil
  | _, _, .nil, p, lam, b₁', h => by simp [Body.family] at h
  | _, _, .disc hd hr, p, lam, b₁', h => by
      rw [fam_fst_disc] at h
      rcases List.mem_append.mp h with h | h
      · rcases SeamRel2.local_cases hd p lam b₁' h with ⟨b, hm, hb⟩ | h2
        · exact Or.inl ⟨b, by rw [fam_fst_disc]; exact List.mem_append_left _ hm, hb⟩
        · exact Or.inr h2
      · rcases BodyRel2.local_cases hr p lam b₁' h with ⟨b, hm, hb⟩ | h2
        · exact Or.inl ⟨b, by rw [fam_fst_disc]; exact List.mem_append_right _ hm, hb⟩
        · exact Or.inr h2
  | _, _, .leg w hr, p, lam, b₁', h => by
      rw [fam_fst_leg] at h
      rcases BodyRel2.local_cases hr p lam b₁' h with ⟨b, hm, hb⟩ | h2
      · exact Or.inl ⟨b, by rw [fam_fst_leg]; exact hm, hb⟩
      · exact Or.inr h2
end

/-- **Seams keep the numbers of the discs, of the strings of the legs and of the room of the cuts of a construction
(C1)**, and its first item. -/
theorem BodyRel2.counts : ∀ (b' b : Body W A), BodyRel2 K Q₂ b' b →
    b'.discs = b.discs ∧ b'.legStrings = b.legStrings ∧ b'.cutRoom = b.cutRoom ∧ b'.headLeg = b.headLeg
  | .nil, .nil, _ => ⟨rfl, rfl, rfl, rfl⟩
  | .disc _ r', .disc _ r, h => by
      cases h with
      | disc _ hr =>
          obtain ⟨h1, h2, h3, -⟩ := BodyRel2.counts r' r hr
          exact ⟨by simp [Body.discs, h1], by simp [Body.legStrings, h2], by simp [Body.cutRoom, h3], rfl⟩
  | .leg w r', .leg _ r, h => by
      cases h with
      | leg _ hr =>
          obtain ⟨h1, h2, h3, h4⟩ := BodyRel2.counts r' r hr
          exact ⟨by simp [Body.discs, h1], by simp [Body.legStrings, h2],
            by simp [Body.cutRoom, legRoom, h3, h4], rfl⟩
  | .nil, .disc _ _, h => by cases h
  | .nil, .leg _ _, h => by cases h
  | .disc _ _, .nil, h => by cases h
  | .disc _ _, .leg _ _, h => by cases h
  | .leg _ _, .nil, h => by cases h
  | .leg _ _, .disc _ _, h => by cases h

end Seam

/-! ## Bounded shortened codes -/

section Bnd

variable {n : ℕ} {H : Type} [Group H] [Fintype H] (σ : Fin n → H) {P : PlusData} (Cat : PlusCatalogue P)
  (ws : WordProgram) (lo : Letter → Fin n)

theorem leafCode_bnd : ∀ w : List (Fin n), (leafCode w).length ≤ w.length + 1 ∧ ∀ u ∈ leafCode w, u.length ≤ 1
  | [] => by simp [leafCode]
  | [a] => by simp [leafCode]
  | a :: b :: w => by
      obtain ⟨h1, h2⟩ := leafCode_bnd (b :: w)
      refine ⟨by simp only [leafCode, List.length_cons] at h1 ⊢; omega, ?_⟩
      intro u hu
      simp only [leafCode, List.mem_cons] at hu
      rcases hu with rfl | hu
      · simp
      · exact h2 u hu

theorem arrBodyItems_length : ∀ b : Body Letter (Section14Composite.Piece P),
    (arrBodyItems Cat ws lo b).length = b.discs + b.legStrings
  | .nil => rfl
  | .disc _ r => by simp [arrBodyItems, Body.discs, Body.legStrings, arrBodyItems_length r]; omega
  | .leg _ r => by simp [arrBodyItems, Body.discs, Body.legStrings, arrBodyItems_length r]; omega

/-- **The items of a shortened code have bounded words**, when the ports of the discs of the family of the body have
at most `N` letters, the permutations have at most `N` elements and the room of the cuts is at most `N - 2`. -/
theorem arrCanon_items_bnd {N : ℕ} (hcard : Fintype.card H ≤ N) :
    ∀ b : Body Letter (Section14Composite.Piece P), (∀ c ∈ b.family.map Prod.fst, c.port.length ≤ N) →
      b.cutRoom + 2 ≤ N → ∀ x ∈ (arrBodyItems Cat ws lo b).map (arrItemCanon σ), x.Bnd N
  | .nil, _, _, x, hx => by simp [arrBodyItems] at hx
  | .disc d r, hp, hc, x, hx => by
      simp only [arrBodyItems, List.map_cons, List.mem_cons] at hx
      rcases hx with rfl | hx
      · have hd : d.port.length ≤ N := hp d (by rw [fam_fst_disc]; exact List.mem_append_left _ (self_mem_fam_fst d))
        have hf := frontCanon_length_lt σ ((Disc.front (plusKinds Cat ws) d).map lo)
        simp only [arrItemCanon, ArrItem.Bnd, List.length_map, List.length_nil, Nat.zero_le, and_true]
        exact ⟨hd, by omega⟩
      · exact arrCanon_items_bnd hcard r
          (fun c hc' => hp c (by rw [fam_fst_disc]; exact List.mem_append_right _ hc'))
          (by simp only [Body.cutRoom] at hc; omega) x hx
  | .leg w r, hp, hc, x, hx => by
      simp only [arrBodyItems, List.map_cons, List.mem_cons] at hx
      rcases hx with rfl | hx
      · obtain ⟨h1, h2⟩ := leafCode_bnd (w.map lo)
        have hw : w.length ≤ legRoom w r + 1 := by unfold legRoom; split <;> omega
        simp only [Body.cutRoom] at hc
        simp only [arrItemCanon, ArrItem.Bnd, IdWordsBnd, List.length_nil, Nat.zero_le, and_true,
          List.length_map] at h1 ⊢
        exact ⟨by omega, fun u hu => by have := h2 u hu; omega⟩
      · exact arrCanon_items_bnd hcard r (fun c hc' => hp c (by rw [fam_fst_leg]; exact hc'))
          (by simp only [Body.cutRoom] at hc; omega) x hx

/-- **A shortened code is bounded**, at most `Dn` items with words of at most `N` letters. -/
theorem arrCanon_bnd {N Dn : ℕ} (hcard : Fintype.card H ≤ N) (hN : 1 ≤ N) (b : Body Letter (Section14Composite.Piece P))
    (hp : ∀ c ∈ b.family.map Prod.fst, c.port.length ≤ N) (hc : b.cutRoom + 2 ≤ N)
    (hD : b.discs + b.legStrings ≤ Dn) :
    ArrCode.Bnd Dn N (arrCanon σ (arrBodyItems Cat ws lo b, [[]])) := by
  refine ⟨⟨?_, arrCanon_items_bnd σ Cat ws lo hcard b hp hc⟩, ?_⟩
  · simp only [arrCanon, List.length_map, arrBodyItems_length]; exact hD
  · simp [arrCanon, IdWordsBnd]; omega

end Bnd

/-! ## At the keys of Rule 1 of the list at the root with seams -/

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

/-- **The bound of the words of the shortened arrangement codes** of the keys of Rule 1: the ports, the shortened fronts
and the legs. -/
def c1ArrN : ℕ := plusPortBound X + 1 + Fintype.card (Equiv.Perm 𝐕) + (concreteLegBound X + 2 + concreteLegBound X) + 2

/-- **The bound of the numbers of the items of the shortened arrangement codes** of the keys of Rule 1. -/
def c1ArrDn : ℕ := 2 * (concreteLegBound X + 2 + concreteLegBound X) + 1

variable {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W)

set_option maxHeartbeats 4000000 in
/-- **The shortened arrangement code of every key of Rule 1 of the list at the root with seams is bounded** (Lemma
14.36; Section 14.10, 'A port is bounded'): at most `c1ArrDn` items, with words of at most `N ≥ c1ArrN` letters. -/
theorem c1ArrCanon_bnd {N Dn : ℕ} (hN : c1ArrN X ≤ N) (hDn : c1ArrDn X ≤ Dn) :
    ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) →
      ∀ t (ht : t < (plusRunList' X H.concrete (plusSeamCands X) x).length),
        ∀ (p : Word) (lam : Option (Term Letter (Section14Composite.Piece (plusDataAt X (routeTyping X) (concExtra X)))))
          (b : Body Letter (Section14Composite.Piece (plusDataAt X (routeTyping X) (concExtra X)))),
          (plusRunList' X H.concrete (plusSeamCands X) x)[t].1 = .local p lam b →
          ArrCode.Bnd Dn N (arrCanon (𝐓𝐋𝐔).σ (arrBodyItems (concreteCat X) r.program
            (plusDataAt X (routeTyping X) (concExtra X)).X.letterOf b, [[]])) := by
  intro x r root h t ht p lam b hb
  have hm := plusListKey_mem_seam X H.concrete x ht
  have hfam := mem_family_of_mem_discPruned _ _ _ hm
  have hΔ' := plusRunDisc'_at_run X H h
  have hrel := discAt'_relR (concreteCat X) (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r)
    (plusSeamCands X) (recordKit X Cp.tagPeriod) r (plusSeamWiresExist X r.program) root
  rw [hΔ'] at hrel
  rcases orel_elim hrel with ⟨h1, -⟩ | ⟨a', Δ, h1, hΔ, hr⟩
  · cases h1
  cases h1
  have hCL := (p2_run_facts H h hΔ).2.2.2.1
  have hself : Disc.local p lam b ∈ (plusRunDisc' X H.concrete (plusSeamCands X) x).family.map Prod.fst := by
    rw [← hb]; exact List.mem_map.mpr ⟨_, hfam, rfl⟩
  have hcard : Fintype.card (Equiv.Perm 𝐕) ≤ N := by unfold c1ArrN at hN; omega
  -- the ports of the discs of the body
  have hp : ∀ c ∈ b.family.map Prod.fst, c.port.length ≤ N := by
    intro c hc
    have hc' := Disc.fam_closed _ _ hself c (by rw [fam_fst_local]; exact List.mem_cons_of_mem _ hc)
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp hc'
    obtain ⟨e₀, he₀, hl⟩ := SeamRel2.port_le (fun _ _ hq => seamPairR_len hq) hr e' he'
    have := portWires_length_le X (hCL.ports e₀ he₀)
    unfold c1ArrN at hN
    omega
  rcases SeamRel2.local_cases hr p lam b hself with ⟨b₀, hb₀, hrb⟩ | ⟨d₁, rfl⟩
  · obtain ⟨e₀, he₀, he₀1⟩ := List.mem_map.mp hb₀
    have hs := hCL.bodies e₀ he₀
    rw [he₀1] at hs
    obtain ⟨hs1, hs2⟩ : Body.Small (concreteLegBound X + 2 + concreteLegBound X)
        (concreteLegBound X + 2 + concreteLegBound X) b₀ := hs
    obtain ⟨c1, c2, c3, -⟩ := BodyRel2.counts b b₀ hrb
    refine arrCanon_bnd (𝐓𝐋𝐔).σ (concreteCat X) r.program _ hcard (by unfold c1ArrN at hN; omega) b hp
      (by unfold c1ArrN at hN; omega) (by unfold c1ArrDn at hDn; omega)
  · refine arrCanon_bnd (𝐓𝐋𝐔).σ (concreteCat X) r.program _ hcard (by unfold c1ArrN at hN; omega) _ hp
      (by simp [Body.cutRoom]; unfold c1ArrN at hN; omega)
      (by simp [Body.discs, Body.legStrings]; unfold c1ArrDn at hDn; omega)

end Concrete

end SymPlGH.Paper.Section14Record

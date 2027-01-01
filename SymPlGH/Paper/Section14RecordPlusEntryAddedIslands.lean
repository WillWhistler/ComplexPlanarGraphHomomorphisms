module

public import SymPlGH.Paper.Section14RecordPlusEntryAddedSites

/-!
# The local tensors of `D⁺` with readers on more legs (Lemma 14.37)

Replacing legs of a compressed expression by legs carrying at least the same variables (`LegSub`: a leg, a reader or
a selection or an identity, standing first in a tensor product, by another such leg that carries a variable wherever
the first one does) keeps its local tensors with their coupons, the flags of their legs only growing
(`wrapUnits_legSub`). The expansion of a detached tree with readers on the added legs is such a replacement
(`treeMap_legSub`, `nodePlus_detached_legSub`). When the decoders of the island core read the listed readouts of the
expansion with readers on the added legs at outputs carrying a variable (`ReadsAligned`), the island sites with the
bank start refine (`islandSitesB_detached_ref`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {n : ℕ} {S : CouponSignature n}

/-- **Two legs, the second carrying a variable wherever the first does.** -/
def LegLeaf (l l' : CExpr S) : Prop := legPiece l = true ∧ legPiece l' = true ∧ (isReadLeg l = true → isReadLeg l' = true)

/-- **A replacement of legs** carrying at least the same variables. -/
inductive LegSub : CExpr S → CExpr S → Prop
  | refl (c : CExpr S) : LegSub c c
  | leaf {l l' r r' : CExpr S} : LegLeaf l l' → LegSub r r' → LegSub (.tensor l r) (.tensor l' r')
  | tensor {f f' g g' : CExpr S} : LegSub f f' → LegSub g g' → LegSub (.tensor f g) (.tensor f' g')
  | comp {f f' g g' : CExpr S} : LegSub f f' → LegSub g g' → LegSub (.comp f g) (.comp f' g')

theorem legPiece_legSub {c c' : CExpr S} (h : LegSub c c') : legPiece c = legPiece c' := by
  cases h <;> rfl

theorem isReadLeg_legSub {c c' : CExpr S} (h : LegSub c c') : isReadLeg c = isReadLeg c' := by
  cases h <;> rfl

theorem isLegChain_legSub {c c' : CExpr S} (h : LegSub c c') : isLegChain c = isLegChain c' := by
  induction h with
  | refl => rfl
  | leaf hl _ ih => simp only [isLegChain, hl.1, hl.2.1, ih]
  | tensor hf _ _ ih => simp only [isLegChain, legPiece_legSub hf, ih]
  | comp => rfl

/-- **The flags of two chains of legs**: pointwise, the second flag set wherever the first is. -/
def FlagsLe (f g : List Bool) : Prop := List.Forall₂ (fun b b' => b = true → b' = true) f g

theorem flagsLe_refl : ∀ f : List Bool, FlagsLe f f
  | [] => List.Forall₂.nil
  | _ :: f => List.Forall₂.cons id (flagsLe_refl f)

theorem chainFlags_legSub {c c' : CExpr S} (h : LegSub c c') : FlagsLe (chainFlags c) (chainFlags c') := by
  induction h with
  | refl c => exact flagsLe_refl _
  | leaf hl _ ih => exact List.Forall₂.cons hl.2.2 ih
  | tensor hf _ _ ih =>
      simp only [chainFlags]
      exact List.Forall₂.cons (fun h => by rwa [← isReadLeg_legSub hf]) ih
  | comp => exact List.Forall₂.nil

/-- **Two local tensors with their legs, the second carrying at least the same variables.** -/
def UnitLe (u u' : WrapUnit S) : Prop := u.1 = u'.1 ∧ FlagsLe u.2.1 u'.2.1 ∧ FlagsLe u.2.2 u'.2.2

theorem unitsLe_refl : ∀ U : List (WrapUnit S), List.Forall₂ UnitLe U U
  | [] => List.Forall₂.nil
  | _ :: U => List.Forall₂.cons ⟨rfl, flagsLe_refl _, flagsLe_refl _⟩ (unitsLe_refl U)

theorem legSub_occ_inv {k : Fin S.coupons} {c : CExpr S} (h : LegSub (.occ k) c) : c = .occ k := by
  cases h; rfl

theorem legSub_occ_inv' {k : Fin S.coupons} {c : CExpr S} (h : LegSub c (.occ k)) : c = .occ k := by
  cases h; rfl

theorem legSub_comp_occ_inv {k : Fin S.coupons} {g c : CExpr S} (h : LegSub (.comp (.occ k) g) c) :
    ∃ g', c = .comp (.occ k) g' ∧ LegSub g g' := by
  cases h with
  | refl => exact ⟨g, rfl, .refl g⟩
  | comp hf hg => rw [legSub_occ_inv hf]; exact ⟨_, rfl, hg⟩

theorem wrapUnits_legPiece {l : CExpr S} (h : legPiece l = true) : wrapUnits l = [] := by
  cases l <;> simp_all [legPiece, wrapUnits]

theorem wrapUnits_comp_of_not {f g : CExpr S} (hg : ∀ k g', g ≠ .comp (.occ k) g') :
    wrapUnits (.comp f g) = wrapUnits f ++ wrapUnits g := by
  cases g with
  | comp a b =>
      cases a with
      | occ k => exact absurd rfl (hg k b)
      | _ => rfl
  | _ => rfl

/-- **A replacement of legs keeps the local tensors**, the flags of their legs only growing. -/
theorem wrapUnits_legSub {c c' : CExpr S} (h : LegSub c c') : List.Forall₂ UnitLe (wrapUnits c) (wrapUnits c') := by
  induction h with
  | refl c => exact unitsLe_refl _
  | leaf hl _ ih =>
      simp only [wrapUnits, wrapUnits_legPiece hl.1, wrapUnits_legPiece hl.2.1, List.nil_append]
      exact ih
  | tensor _ _ ihf ihg => exact List.rel_append ihf ihg
  | @comp f f' g g' hf hg ihf ihg =>
      by_cases hform : ∃ k g₀, g = .comp (.occ k) g₀
      · obtain ⟨k, g₀, rfl⟩ := hform
        obtain ⟨g₀', rfl, hg₀⟩ := legSub_comp_occ_inv hg
        have e1 := isLegChain_legSub hf
        have e2 := isLegChain_legSub hg₀
        by_cases hc : isLegChain f = true ∧ isLegChain g₀ = true
        · have hc' : isLegChain f' = true ∧ isLegChain g₀' = true := by rw [← e1, ← e2]; exact hc
          simp only [wrapUnits, hc.1, hc.2, hc'.1, hc'.2, Bool.and_self, ↓reduceIte]
          exact List.Forall₂.cons ⟨rfl, chainFlags_legSub hf, chainFlags_legSub hg₀⟩ List.Forall₂.nil
        · have hn : (isLegChain f && isLegChain g₀) = false := by
            cases h1 : isLegChain f <;> cases h2 : isLegChain g₀ <;> simp_all
          have hn' : (isLegChain f' && isLegChain g₀') = false := by rw [← e1, ← e2]; exact hn
          simp only [wrapUnits, hn, hn', Bool.false_eq_true, ↓reduceIte]
          exact List.rel_append ihf ihg
      · have hg' : ∀ k g₀', g' ≠ .comp (.occ k) g₀' := by
          intro k g₀' e
          subst e
          cases hg with
          | refl => exact hform ⟨k, g₀', rfl⟩
          | comp h1 h2 =>
              rw [legSub_occ_inv' h1] at hform
              exact hform ⟨k, _, rfl⟩
        rw [wrapUnits_comp_of_not (fun k g₀ e => hform ⟨k, g₀, e⟩), wrapUnits_comp_of_not hg']
        exact List.rel_append ihf ihg

/-! ## The expansion of a detached tree -/

section Detached

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

theorem readsAt_legSub {lg lg' : ℕ → Letter → CExpr P.R.signature} (h : ∀ o a, LegLeaf (lg o a) (lg' o a)) :
    ∀ (o : ℕ) (w : Word), LegSub (Cat.readsAt ws lg o w) (Cat.readsAt ws lg' o w)
  | _, [] => .refl _
  | o, a :: rest => .leaf (h o a) (readsAt_legSub h (o + 1) rest)

variable {leg leg' : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {i : ℕ}
  (h : ∀ j o a, LegLeaf (leg i j o a) (leg' i j o a))
include h

theorem occAt_legSub (j : ℕ) (k : Option (Fin P.R.signature.coupons)) (u v : Word) :
    OptRel LegSub (Cat.occAt ws leg i j k u v) (Cat.occAt ws leg' i j k u v) := by
  cases k with
  | none => trivial
  | some k =>
      exact .comp (readsAt_legSub Cat ws (h j) 0 u) (.comp (.refl _) (readsAt_legSub Cat ws (h j) u.length v))

theorem readoutMap_legSub (s : Bool) (k : ℕ) :
    ∀ (dd p j : ℕ), OptRel LegSub (Cat.readoutMap ws leg i s k dd p j) (Cat.readoutMap ws leg' i s k dd p j)
  | 0, _, j => occAt_legSub Cat ws h j _ _ _
  | dd + 1, p, j => by
      simp only [PlusCatalogue.readoutMap]
      refine OptRel.bind_same _ fun xz => OptRel.map (readoutMap_legSub s k dd xz.2 j) fun a b hab => ?_
      exact .comp (.refl _) (.comp (.refl _) (.tensor (.refl _) (.tensor hab (.refl _))))

mutual
theorem treeMap_legSub (s : Bool) : ∀ (t : RTree) (j : ℕ),
    OptRel (fun a b => LegSub a.1 b.1 ∧ a.2 = b.2) (Cat.treeMap ws leg i s t j) (Cat.treeMap ws leg' i s t j)
  | .equality cs, j => forestMap_legSub s cs j
  | .crossing _ p inv c, j => by
      simp only [PlusCatalogue.treeMap]
      exact OptRel.map (treeMap_legSub s c j) fun a b hab =>
        ⟨.comp (.refl _) (.comp (.refl _) (.tensor (.refl _) (.tensor hab.1 (.refl _)))), hab.2⟩
  | .readout _ k p dd, j => by
      simp only [PlusCatalogue.treeMap]
      exact OptRel.map (readoutMap_legSub Cat ws h s k dd p j) fun a b hab => ⟨hab, rfl⟩
  | .corner _, _ => trivial

theorem forestMap_legSub (s : Bool) : ∀ (cs : RForest) (j : ℕ),
    OptRel (fun a b => LegSub a.1 b.1 ∧ a.2 = b.2) (Cat.forestMap ws leg i s cs j) (Cat.forestMap ws leg' i s cs j)
  | .nil, _ => trivial
  | .cons t .nil, j => treeMap_legSub s t j
  | .cons t (.cons t' rest), j => by
      simp only [PlusCatalogue.forestMap]
      refine OptRel.bind (occAt_legSub Cat ws h j _ _ _) fun dup dup' hdup =>
        OptRel.bind (treeMap_legSub s t (j + 1)) fun tj tj' htj => ?_
      rw [← htj.2]
      exact OptRel.map (forestMap_legSub s (.cons t' rest) tj.2) fun a b hab =>
        ⟨.comp hdup (.tensor hab.1 htj.1), hab.2⟩
end

end Detached

/-! ## The detached node -/

section Node

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (ws : WordProgram)

/-- The relation of the expansions of a detached tree with more variables: the same inclusion, followed by rests
related by a replacement of legs. -/
def DetachedRel (t : RTree) (w : ℕ) (lg : ℕ → Letter → CExpr P.R.signature) (c c' : CExpr P.R.signature) : Prop :=
  ∃ (m : Letter) (k : Fin P.R.signature.coupons) (a b g a' b' g' : CExpr P.R.signature),
    (K.detached t ws w).src = [m] ∧ Cat.inclusion (Cat.side m) m = some k ∧
    c = .comp (Cat.wrapOcc ws lg k (Cat.wl m) [Cat.colourLetter (Cat.side m) true, Cat.colourLetter (Cat.side m) false])
      (.comp (.tensor a b) g) ∧
    c' = .comp (Cat.wrapOcc ws lg k (Cat.wl m) [Cat.colourLetter (Cat.side m) true, Cat.colourLetter (Cat.side m) false])
      (.comp (.tensor a' b') g') ∧
    LegSub (.comp (.tensor a b) g) (.comp (.tensor a' b') g')

theorem nodePlus_detached_legSub {leg leg' : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {i : ℕ}
    (h : ∀ j o a, LegLeaf (leg i j o a) (leg' i j o a)) (h0 : leg i 0 = leg' i 0)
    (legs : ℕ → Option (List Item × List Item)) (env env' : ℕ → Option (CExpr P.R.signature)) (t : RTree) (w : ℕ) :
    OptRel (DetachedRel Cat K ws t w (leg i 0)) (Cat.nodePlus ws leg K legs env i (.detached t w))
      (Cat.nodePlus ws leg' K legs env' i (.detached t w)) := by
  simp only [PlusCatalogue.nodePlus]
  split
  · rename_i m hm
    cases hinc : Cat.inclusion (Cat.side m) m with
    | none => simp [PlusCatalogue.occAt, hinc]; trivial
    | some k =>
        simp only [PlusCatalogue.occAt, hinc, Option.map_some, Option.bind_some]
        rw [← h0]
        refine OptRel.bind (occAt_legSub Cat ws h 1 _ _ _) fun one one' hone =>
          OptRel.bind (treeMap_legSub Cat ws h _ t 2) fun tm tm' htm => ?_
        rw [← htm.2]
        refine OptRel.bind (occAt_legSub Cat ws h tm.2 _ _ _) fun two two' htwo => ?_
        refine OptRel.map_same _ fun l => ⟨m, k, _, _, _, _, _, _, hm, hinc, rfl, rfl, ?_⟩
        exact .comp (.tensor (.refl _) (.tensor (.comp hone htm.1) (.refl _))) (.comp (.refl _) (.tensor htwo (.refl _)))
  · trivial

end Node

/-! ## Decoders reading readouts at outputs carrying a variable -/

section Aligned

variable {n : ℕ} {S : CouponSignature n}

/-- **The decoders read the listed readouts in order at outputs carrying a variable**: past the forced local tensors,
the `m`-th decoder reads its first `m'` outputs of the `m`-th listed readout, each carrying a variable. -/
inductive ReadsAligned (fc : Fin S.coupons → Bool) : List (WrapUnit S) → List (Fin S.coupons × ℕ) → Prop
  | nil : ReadsAligned fc [] []
  | forced {u : WrapUnit S} {U : List (WrapUnit S)} {D : List (Fin S.coupons × ℕ)} :
      fc u.1 = true → ReadsAligned fc U D → ReadsAligned fc (u :: U) D
  | readout {k : Fin S.coupons} {a g : List Bool} {U : List (WrapUnit S)} {D : List (Fin S.coupons × ℕ)}
      {dk : Fin S.coupons} {m : ℕ} :
      fc k = false → m ≤ g.length → (∀ o < m, g.getD o false = true) → ReadsAligned fc U D →
      ReadsAligned fc ((k, a, g) :: U) ((dk, m) :: D)

theorem FlagsLe.length_eq {f g : List Bool} (h : FlagsLe f g) : f.length = g.length := List.Forall₂.length_eq h

theorem FlagsLe.getD {f g : List Bool} (h : FlagsLe f g) : ∀ o, f.getD o false = true → g.getD o false = true := by
  induction h with
  | nil => intro o ho; simp at ho
  | cons hb _ ih =>
      intro o ho
      cases o with
      | zero => simpa using hb (by simpa using ho)
      | succ o => simpa using ih o (by simpa using ho)

theorem FlagsLe.count_le {f g : List Bool} (h : FlagsLe f g) : f.count true ≤ g.count true := by
  induction h with
  | nil => simp
  | @cons b b' l l' hb _ ih =>
      rw [List.count_cons, List.count_cons]
      cases b <;> cases b' <;> simp_all <;> omega

/-- **Units with more variables, their decoders aligned, are related for the island sites.** -/
theorem unitsRef_of_aligned (fc : Fin S.coupons → Bool) {Up : List (WrapUnit S)} {D : List (Fin S.coupons × ℕ)}
    (ha : ReadsAligned fc Up D) : ∀ {U : List (WrapUnit S)}, List.Forall₂ UnitLe U Up → UnitsRef fc U Up D := by
  induction ha with
  | nil => intro U hU; cases hU; exact .nil
  | @forced up Up D hfc _ ih =>
      intro U hU
      cases hU with
      | cons hu hU =>
          exact .forced (by rw [hu.1]; exact hfc) hu.1.symm hu.2.1.count_le hu.2.2.count_le (ih hU)
  | @readout k a g Up D dk m hk hm hg _ ih =>
      intro U hU
      cases hU with
      | @cons u _ _ _ hu hU =>
          obtain ⟨k', a', f⟩ := u
          obtain ⟨e, ha', hf⟩ := hu
          simp only at e ha' hf
          subst e
          exact .readout hk ha'.count_le hf.length_eq hf.getD (by rw [hf.length_eq]; exact hm) hg (ih hU)

/-- **The decoders pair with the listed readouts in order**: past the forced local tensors, the `m`-th decoder reads
as many outputs as the `m`-th listed readout has target legs. -/
inductive ReadsAlignedLen (fc : Fin S.coupons → Bool) : List (WrapUnit S) → List (Fin S.coupons × ℕ) → Prop
  | nil : ReadsAlignedLen fc [] []
  | forced {u : WrapUnit S} {U : List (WrapUnit S)} {D : List (Fin S.coupons × ℕ)} :
      fc u.1 = true → ReadsAlignedLen fc U D → ReadsAlignedLen fc (u :: U) D
  | readout {k : Fin S.coupons} {a g : List Bool} {U : List (WrapUnit S)} {D : List (Fin S.coupons × ℕ)}
      {dk : Fin S.coupons} {m : ℕ} :
      fc k = false → m = g.length → ReadsAlignedLen fc U D → ReadsAlignedLen fc ((k, a, g) :: U) ((dk, m) :: D)

/-- **Paired decoders read at outputs carrying a variable** when every target leg of a listed readout carries one. -/
theorem readsAligned_of_len (fc : Fin S.coupons → Bool) {U : List (WrapUnit S)} {D : List (Fin S.coupons × ℕ)}
    (h : ReadsAlignedLen fc U D)
    (hall : ∀ u ∈ U, fc u.1 = false → ∀ o < u.2.2.length, u.2.2.getD o false = true) : ReadsAligned fc U D := by
  induction h with
  | nil => exact .nil
  | forced hu _ ih => exact .forced hu (ih fun u hu' => hall u (List.mem_cons_of_mem _ hu'))
  | @readout k a g U D dk m hk hm _ ih =>
      refine .readout hk (le_of_eq hm) (fun o ho => ?_) (ih fun u hu' => hall u (List.mem_cons_of_mem _ hu'))
      exact hall (k, a, g) List.mem_cons_self hk o (by simp only; omega)

end Aligned

section NodeSites

variable {P : PlusData} (Cat : PlusCatalogue P) (Ev : EvalData (P := P)) (K : RecordKit) (ws : WordProgram) {d : ℕ}

/-- **The island sites with the bank start of a detached tree refine** with readers on more legs, when the decoders
of its evaluation read the listed readouts of the expansion with more readers at outputs carrying a variable. -/
theorem islandSitesB_detached_ref (fc : Fin P.R.signature.coupons → Bool) (c₁ : Fin d)
    {leg leg' : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {i : ℕ}
    (h : ∀ j o a, LegLeaf (leg i j o a) (leg' i j o a)) (h0 : leg i 0 = leg' i 0)
    (hK : ∀ t ws w m, (K.detached t ws w).src = [m] → m.2 = false)
    (hfc : ∀ (m : Letter) (k : Fin P.R.signature.coupons), m.2 = false → Cat.inclusion (Cat.side m) m = some k →
      fc k = true)
    (legs : ℕ → Option (List Item × List Item)) (env env' : ℕ → Option (CExpr P.R.signature)) (t : RTree) (w : ℕ)
    (privE : Option (CExpr P.R.signature))
    (halign : ∀ c' cp, privE = some c' → Cat.nodePlus ws leg' K legs env' i (.detached t w) = some cp →
      ReadsAligned fc (wrapUnits cp).tail (decoderUnits c')) :
    OptRel SiteRefE ((Cat.nodePlus ws leg K legs env i (.detached t w)).bind fun c =>
        privE.map fun c' => islandSitesB fc c₁ c c')
      ((Cat.nodePlus ws leg' K legs env' i (.detached t w)).bind fun c =>
        privE.map fun c' => islandSitesB fc c₁ c c') := by
  have hn := nodePlus_detached_legSub Cat K ws h h0 legs env env' t w
  revert halign hn
  cases Cat.nodePlus ws leg K legs env i (.detached t w) <;>
    cases Cat.nodePlus ws leg' K legs env' i (.detached t w) <;> intro halign hn <;> simp only [OptRel] at hn
  · trivial
  · rename_i c cp
    obtain ⟨m, k, a, b, g, a', b', g', hm, hinc, rfl, rfl, hsub⟩ := hn
    simp only [Option.bind_some]
    cases privE with
    | none => trivial
    | some c' =>
        simp only [Option.map_some]
        have hlp : ∀ o x, legPiece (leg i 0 o x) = true := fun o x => (h 0 o x).1
        have hw := wrapUnits_wrapOcc_comp Cat ws (leg i 0) hlp k (Cat.wl m)
          [Cat.colourLetter (Cat.side m) true, Cat.colourLetter (Cat.side m) false] a b g
        have hwp := wrapUnits_wrapOcc_comp Cat ws (leg i 0) hlp k (Cat.wl m)
          [Cat.colourLetter (Cat.side m) true, Cat.colourLetter (Cat.side m) false] a' b' g'
        have hal := halign c' _ rfl rfl
        rw [hwp, List.tail_cons] at hal
        exact islandSitesB_ref fc c₁ hw hwp (hfc m k (hK t ws w m hm) hinc)
          (unitsRef_of_aligned fc hal (wrapUnits_legSub hsub))

end NodeSites

end SymPlGH.Paper.Section14Record

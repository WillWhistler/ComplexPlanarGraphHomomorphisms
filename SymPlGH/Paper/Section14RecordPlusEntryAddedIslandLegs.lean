module

public import SymPlGH.Paper.Section14RecordPlusEntryAddedIslands
public import SymPlGH.Paper.Section14RecordPlusEntryIslandKitLegs

/-!
# The listed readouts of `D⁺` with readers on the added legs (Section 14.10; Lemma 14.37)

With readers on the target legs read backwards (`Record.addStarts`), every target leg of a listed readout of a
detached tree carries a variable: a target leg read forwards is a selection, one read backwards a reader
(`isReadLeg_addStarts_of_legWords`). So every local tensor of the tree of a detached tree is an equality tensor of
three legs or carries a variable on every output (`treeMap_units`), and the local tensors of the expansion of a
detached tree after its inclusion are the equality tensors of one and two legs, those of its tree, and nothing else
(`wrapUnits_detached_rest`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

/-! ## Expressions without occurrences -/

section NoOcc

variable {n : ℕ} {S : CouponSignature n}

/-- An expression without occurrences. -/
def NoOcc : CExpr S → Prop
  | .occ _ => False
  | .comp f g => NoOcc f ∧ NoOcc g
  | .tensor f g => NoOcc f ∧ NoOcc g
  | _ => True

theorem wrapUnits_noOcc : ∀ {c : CExpr S}, NoOcc c → wrapUnits c = []
  | .occ _, h => h.elim
  | .comp f g, h => by
      have hf := wrapUnits_noOcc h.1
      by_cases hg : ∃ k g₀, g = .comp (.occ k) g₀
      · obtain ⟨k, g₀, rfl⟩ := hg
        exact h.2.1.elim
      · rw [wrapUnits_comp_of_not (fun k g₀ e => hg ⟨k, g₀, e⟩), hf, wrapUnits_noOcc h.2]; rfl
  | .tensor f g, h => by simp only [wrapUnits, wrapUnits_noOcc h.1, wrapUnits_noOcc h.2]; rfl
  | .read _, _ => rfl
  | .select _, _ => rfl
  | .identity _, _ => rfl
  | .cup _, _ => rfl
  | .cap _, _ => rfl
  | .table _ _ _, _ => rfl

theorem wrapUnits_tensor (f g : CExpr S) : wrapUnits (.tensor f g) = wrapUnits f ++ wrapUnits g := rfl

/-- **The local tensors of a frame around an expression** are those of the expression. -/
theorem wrapUnits_frame {A B C D E G : CExpr S} (inner : CExpr S) (hA : NoOcc A) (hB : NoOcc B) (hC : NoOcc C)
    (hD : NoOcc D) (hE : NoOcc E) (hG : NoOcc G) :
    wrapUnits (.comp (.tensor A B) (.comp (.tensor C D) (.tensor E (.tensor inner G)))) = wrapUnits inner := by
  rw [wrapUnits_comp_of_not (fun k g e => by cases e), wrapUnits_comp_of_not (fun k g e => by cases e)]
  simp only [wrapUnits, wrapUnits_noOcc hA, wrapUnits_noOcc hB, wrapUnits_noOcc hC, wrapUnits_noOcc hD,
    wrapUnits_noOcc hE, wrapUnits_noOcc hG, List.nil_append, List.append_nil]

/-- **The flags of a chain of readers.** -/
theorem chainFlags_legChain_eq (lg : ℕ → Letter → CExpr S) (c₀ : CExpr S) (hc₀ : ∀ f g, c₀ ≠ .tensor f g) :
    ∀ (o : ℕ) (w : Word), chainFlags (legChain lg c₀ o w) = legFlagsOf (fun o a => isReadLeg (lg o a)) o w
  | o, [] => by cases c₀ <;> first | rfl | exact absurd rfl (hc₀ _ _)
  | o, a :: rest => by
      simp only [legChain, chainFlags, legFlagsOf, chainFlags_legChain_eq lg c₀ hc₀ (o + 1) rest]

end NoOcc

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

theorem noOccLeaves_idPorts : ∀ ps : List (ℕ × Bool), NoOcc (Cat.idPorts ws ps)
  | [] => trivial
  | [_] => trivial
  | _ :: _ :: ps => ⟨trivial, noOccLeaves_idPorts (_ :: ps)⟩

theorem noOccLeaves_crossRight (s c : Bool) : ∀ ps : List (ℕ × Bool), NoOcc (Cat.crossRight ws s c ps)
  | [] => trivial
  | p :: ps => ⟨⟨⟨⟨trivial, trivial, trivial⟩, ⟨trivial, trivial, trivial⟩, trivial, trivial, trivial⟩,
      noOccLeaves_idPorts Cat ws ps⟩, trivial, noOccLeaves_crossRight s c ps⟩

theorem noOccLeaves_crossLeftRev (s c : Bool) : ∀ ps : List (ℕ × Bool), NoOcc (Cat.crossLeftRev ws s c ps)
  | [] => trivial
  | q :: rest => ⟨⟨noOccLeaves_idPorts Cat ws _, trivial⟩, noOccLeaves_crossLeftRev s c rest, trivial⟩

theorem noOccLeaves_crossLeft (s c : Bool) (ps : List (ℕ × Bool)) : NoOcc (Cat.crossLeft ws s c ps) :=
  noOccLeaves_crossLeftRev Cat ws s c ps.reverse

theorem chainFlags_readsAt (lg : ℕ → Letter → CExpr P.R.signature) (o : ℕ) (w : Word) :
    chainFlags (Cat.readsAt ws lg o w) = legFlagsOf (fun o a => isReadLeg (lg o a)) o w := by
  rw [readsAt_eq_legChain, chainFlags_legChain_eq _ _ (fun f g h => by cases h)]

/-- **The local tensor with its legs of a local tensor.** -/
theorem wrapUnits_wrapOcc (lg : ℕ → Letter → CExpr P.R.signature) (hlg : ∀ o a, legPiece (lg o a) = true)
    (k : Fin P.R.signature.coupons) (u v : Word) :
    wrapUnits (Cat.wrapOcc ws lg k u v) =
      [(k, legFlagsOf (fun o a => isReadLeg (lg o a)) 0 u, legFlagsOf (fun o a => isReadLeg (lg o a)) u.length v)] := by
  have h1 := isLegChain_readsAt Cat ws lg hlg 0 u
  have h2 := isLegChain_readsAt Cat ws lg hlg u.length v
  simp only [PlusCatalogue.wrapOcc, wrapUnits, h1, h2, Bool.and_self, ↓reduceIte, chainFlags_readsAt]

/-! ## The units of a tree -/

/-- **A local tensor of a tree that is an equality tensor of three legs or carries a variable on every output.** -/
def TreeUnitOK (s : Bool) (u : WrapUnit P.R.signature) : Prop :=
  Cat.eqDup s = some u.1 ∨ ∀ o < u.2.2.length, u.2.2.getD o false = true

variable {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {i : ℕ}
  (hlp : ∀ j o a, legPiece (leg i j o a) = true)

theorem legFlagsOf_all {mk : ℕ → Letter → Bool} (o : ℕ) (w : Word) (h : ∀ k a, k < w.length → mk (o + k) a = true) :
    ∀ k < (legFlagsOf mk o w).length, (legFlagsOf mk o w).getD k false = true := by
  intro k hk
  rw [length_legFlagsOf] at hk
  exact legFlagsOf_getD_true o w h k hk

include hlp in
theorem readoutMap_units (s : Bool) (k : ℕ) :
    ∀ (dd p j : ℕ) (c : CExpr P.R.signature), Cat.readoutMap ws leg i s k dd p j = some c →
      (∀ o a, 1 ≤ o → o < 1 + (Cat.wl (Cat.readoutWire s k)).length → isReadLeg (leg i j o a) = true) →
      ∀ x ∈ wrapUnits c, TreeUnitOK Cat s x
  | 0, _, j, c, hc, hr => by
      simp only [PlusCatalogue.readoutMap, PlusCatalogue.occSelAt, PlusCatalogue.occAt, Option.map_eq_some_iff] at hc
      obtain ⟨kk, -, rfl⟩ := hc
      rw [wrapUnits_wrapOcc Cat ws (leg i j) (hlp j)]
      intro x hx
      simp only [List.mem_singleton] at hx
      subst hx
      right
      refine legFlagsOf_all _ _ fun k' a hk' => hr _ a (by simp) ?_
      simp only [List.length_singleton] at hk' ⊢; omega
  | dd + 1, p, j, c, hc, hr => by
      simp only [PlusCatalogue.readoutMap, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc
      obtain ⟨xz, -, inner, hin, rfl⟩ := hc
      rw [wrapUnits_comp_of_not (fun k g e => by cases e), wrapUnits_comp_of_not (fun k g e => by cases e)]
      simp only [wrapUnits, wrapUnits_noOcc (noOccLeaves_crossRight Cat ws _ _ _), List.nil_append, List.append_nil]
      exact readoutMap_units s k dd xz.2 j inner hin hr

/-- The hypothesis on the legs of the listed readouts of a tree: every target leg of a listed readout carries a
variable. -/
def ReadoutLegsRead (s : Bool) (t : RTree) (j : ℕ) : Prop :=
  ∀ jp ∈ (RTree.readoutLegs [] t j).1, ∀ k,
    (jp.1, [Cat.colourLetter s false], Cat.wl (Cat.readoutWire s k)) ∈ (RTree.localWords Cat s t j).1 →
    ∀ o a, 1 ≤ o → o < 1 + (Cat.wl (Cat.readoutWire s k)).length → isReadLeg (leg i jp.1 o a) = true

/-- The hypothesis on the legs of the listed readouts of a forest. -/
def ReadoutLegsReadF (s : Bool) (cs : RForest) (j : ℕ) : Prop :=
  ∀ jp ∈ (RForest.readoutLegs [] cs j).1, ∀ k,
    (jp.1, [Cat.colourLetter s false], Cat.wl (Cat.readoutWire s k)) ∈ (RForest.localWords Cat s cs j).1 →
    ∀ o a, 1 ≤ o → o < 1 + (Cat.wl (Cat.readoutWire s k)).length → isReadLeg (leg i jp.1 o a) = true

mutual
theorem treeMap_snd (s : Bool) : ∀ (t : RTree) (j : ℕ) (e : CExpr P.R.signature × ℕ),
    Cat.treeMap ws leg i s t j = some e → e.2 = (RTree.localWords Cat s t j).2
  | .equality cs, j, e, h => by
      simp only [PlusCatalogue.treeMap] at h
      simp only [RTree.localWords]
      exact forestMap_snd s cs j e h
  | .crossing _ p inv c, j, e, h => by
      simp only [PlusCatalogue.treeMap, Option.map_eq_some_iff] at h
      obtain ⟨cj, hcj, rfl⟩ := h
      simp only [RTree.localWords]
      exact treeMap_snd s c j cj hcj
  | .readout _ k p dd, j, e, h => by
      simp only [PlusCatalogue.treeMap, Option.map_eq_some_iff] at h
      obtain ⟨c, -, rfl⟩ := h
      rfl
  | .corner _, _, _, h => by simp [PlusCatalogue.treeMap] at h

theorem forestMap_snd (s : Bool) : ∀ (cs : RForest) (j : ℕ) (e : CExpr P.R.signature × ℕ),
    Cat.forestMap ws leg i s cs j = some e → e.2 = (RForest.localWords Cat s cs j).2
  | .nil, _, _, h => by simp [PlusCatalogue.forestMap] at h
  | .cons t .nil, j, e, h => by
      simp only [PlusCatalogue.forestMap] at h
      simp only [RForest.localWords]
      exact treeMap_snd s t j e h
  | .cons t (.cons t' rest), j, e, h => by
      simp only [PlusCatalogue.forestMap, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨dup, -, tj, htj, rj, hrj, rfl⟩ := h
      simp only [RForest.localWords]
      rw [forestMap_snd s (.cons t' rest) tj.2 rj hrj, treeMap_snd s t (j + 1) tj htj]
end

include hlp in
mutual
theorem treeMap_units (s : Bool) : ∀ (t : RTree) (j : ℕ) (e : CExpr P.R.signature × ℕ),
    Cat.treeMap ws leg i s t j = some e → ReadoutLegsRead Cat (leg := leg) (i := i) s t j →
      ∀ x ∈ wrapUnits e.1, TreeUnitOK Cat s x
  | .equality cs, j, e, h, hr => by
      simp only [PlusCatalogue.treeMap] at h
      exact forestMap_units s cs j e h (by simpa [ReadoutLegsRead, ReadoutLegsReadF, RTree.readoutLegs,
        RTree.localWords] using hr)
  | .crossing _ p inv c, j, e, h, hr => by
      simp only [PlusCatalogue.treeMap, Option.map_eq_some_iff] at h
      obtain ⟨cj, hcj, rfl⟩ := h
      simp only
      rw [wrapUnits_comp_of_not (fun k g e => by cases e), wrapUnits_comp_of_not (fun k g e => by cases e)]
      simp only [wrapUnits, wrapUnits_noOcc (noOccLeaves_crossRight Cat ws _ _ _), List.nil_append, List.append_nil]
      exact treeMap_units s c j cj hcj (by simpa [ReadoutLegsRead, RTree.readoutLegs, RTree.localWords] using hr)
  | .readout _ k p dd, j, e, h, hr => by
      simp only [PlusCatalogue.treeMap, Option.map_eq_some_iff] at h
      obtain ⟨c, hc, rfl⟩ := h
      exact readoutMap_units Cat ws hlp s k dd p j c hc
        (hr (j, peelNode [] p dd) (by simp [RTree.readoutLegs]) k (by simp [RTree.localWords]))
  | .corner _, _, _, h, _ => by simp [PlusCatalogue.treeMap] at h

theorem forestMap_units (s : Bool) : ∀ (cs : RForest) (j : ℕ) (e : CExpr P.R.signature × ℕ),
    Cat.forestMap ws leg i s cs j = some e → ReadoutLegsReadF Cat (leg := leg) (i := i) s cs j →
      ∀ x ∈ wrapUnits e.1, TreeUnitOK Cat s x
  | .nil, _, _, h, _ => by simp [PlusCatalogue.forestMap] at h
  | .cons t .nil, j, e, h, hr => by
      simp only [PlusCatalogue.forestMap] at h
      exact treeMap_units s t j e h (by simpa [ReadoutLegsRead, ReadoutLegsReadF, RForest.readoutLegs,
        RForest.localWords] using hr)
  | .cons t (.cons t' rest), j, e, h, hr => by
      simp only [PlusCatalogue.forestMap, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨dup, hdup, tj, htj, rj, hrj, rfl⟩ := h
      simp only [PlusCatalogue.occAt, Option.map_eq_some_iff] at hdup
      obtain ⟨kd, hkd, rfl⟩ := hdup
      have hsnd := treeMap_snd Cat ws s t (j + 1) tj htj
      rw [wrapUnits_comp_of_not (fun k g e => by cases e), wrapUnits_wrapOcc Cat ws (leg i j) (hlp j),
        wrapUnits_tensor]
      simp only [List.mem_append, List.mem_singleton]
      rintro x (hx | hx | hx)
      · subst hx
        exact Or.inl hkd
      · refine forestMap_units s (.cons t' rest) tj.2 rj hrj ?_ x hx
        intro jp hjp k hk o a h1 h2
        rw [hsnd] at hjp hk
        refine hr jp ?_ k ?_ o a h1 h2
        · simp only [RForest.readoutLegs, List.mem_append]
          right
          rw [readoutLegs_snd_eq_localWords Cat [] s t (j + 1)]
          exact hjp
        · simp only [RForest.localWords, List.mem_cons, List.mem_append]
          right; right
          exact hk
      · refine treeMap_units s t (j + 1) tj htj ?_ x hx
        intro jp hjp k hk o a h1 h2
        refine hr jp ?_ k ?_ o a h1 h2
        · simp only [RForest.readoutLegs, List.mem_append]; left; exact hjp
        · simp only [RForest.localWords, List.mem_cons, List.mem_append]; right; left; exact hk
end

/-! ## Readers on every target leg of a listed readout -/

section Legs

variable (K : RecordKit) (r : Record)

/-- **With readers on the added legs, every target leg of a local tensor that carries no wire across carries a
variable**: a selection where it is read forwards, a reader where it is read backwards. -/
theorem isReadLeg_addStarts_of_legWords (starts : ℕ → ℕ → ℕ → Bool) {i j o : ℕ} {u v : Word}
    (hfn : Record.fwdNode r i j = true) (hw : Record.legWords Cat K r i j = some (u, v)) (h1 : u.length ≤ o)
    (h2 : o < u.length + v.length) (a : Letter) :
    isReadLeg (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.addStarts Cat K r starts) i j o a) = true := by
  unfold PlusCatalogue.stdLegS
  cases hsel : Record.fwdOut Cat K r i j o
  · have hb : Record.bwdOut Cat K r i j o = true := by
      unfold Record.fwdOut at hsel
      rw [hfn, hw, Bool.true_and] at hsel
      unfold fwdOutLeg at hsel
      unfold Record.bwdOut
      rw [hfn, hw, Bool.true_and]
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, Bool.not_eq_false'] at hsel
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      rcases hsel with (h | h) | h
      · omega
      · omega
      · exact ⟨⟨h1, h2⟩, h⟩
    simp only [PlusCatalogue.stdLeg, Record.addStarts, hb, Bool.or_true, ↓reduceIte, Bool.false_eq_true]
    rfl
  · simp only [↓reduceIte]; rfl

/-- **The listed readouts of a detached tree carry a variable on every target leg** with readers on the added
legs. -/
theorem readoutLegsRead_addStarts (starts : ℕ → ℕ → ℕ → Bool) {i : ℕ} {t : RTree} {w : ℕ}
    (hi : r.exprs.getD i (.cup 0) = .detached t w) {m : Letter} (hm : (K.detached t r.program w).src = [m]) :
    ReadoutLegsRead Cat (leg := Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.addStarts Cat K r starts))
      (i := i) (Cat.side m) t 2 := by
  intro jp hjp k hk o a h1 h2
  have hfn : Record.fwdNode r i jp.1 = true := by
    unfold Record.fwdNode
    rw [hi]
    exact List.any_eq_true.mpr ⟨jp, hjp, by simp⟩
  have hw := legWords_of_mem_localWords Cat K r hi hm hk
  exact isReadLeg_addStarts_of_legWords Cat K r starts hfn hw (by simpa using h1) (by simpa using h2) a

end Legs

/-! ## The local tensors of a detached tree after its inclusion -/

section Rest

variable {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {i : ℕ}

theorem readoutMap_not_occComp (s : Bool) (k : ℕ) :
    ∀ (dd p j : ℕ) (c : CExpr P.R.signature), Cat.readoutMap ws leg i s k dd p j = some c →
      ∀ kk g, c ≠ .comp (.occ kk) g
  | 0, _, j, c, hc, kk, g, e => by
      simp only [PlusCatalogue.readoutMap, PlusCatalogue.occSelAt, PlusCatalogue.occAt, Option.map_eq_some_iff] at hc
      obtain ⟨k', -, rfl⟩ := hc
      simp only [PlusCatalogue.wrapOcc, CExpr.comp.injEq] at e
      cases hw : [Cat.colourLetter s false] with
      | nil => simp at hw
      | cons a rest =>
          rw [hw] at e
          simp [PlusCatalogue.readsAt] at e
  | dd + 1, p, j, c, hc, kk, g, e => by
      simp only [PlusCatalogue.readoutMap, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc
      obtain ⟨xz, -, inner, -, rfl⟩ := hc
      cases e

mutual
theorem treeMap_not_occComp (s : Bool) : ∀ (t : RTree) (j : ℕ) (e : CExpr P.R.signature × ℕ),
    Cat.treeMap ws leg i s t j = some e → ∀ kk g, e.1 ≠ .comp (.occ kk) g
  | .equality cs, j, e, h => by
      simp only [PlusCatalogue.treeMap] at h
      exact forestMap_not_occComp s cs j e h
  | .crossing _ p inv c, j, e, h => by
      simp only [PlusCatalogue.treeMap, Option.map_eq_some_iff] at h
      obtain ⟨cj, -, rfl⟩ := h
      intro kk g e; cases e
  | .readout _ k p dd, j, e, h => by
      simp only [PlusCatalogue.treeMap, Option.map_eq_some_iff] at h
      obtain ⟨c, hc, rfl⟩ := h
      exact readoutMap_not_occComp Cat ws s k dd p j c hc
  | .corner _, _, _, h => by simp [PlusCatalogue.treeMap] at h

theorem forestMap_not_occComp (s : Bool) : ∀ (cs : RForest) (j : ℕ) (e : CExpr P.R.signature × ℕ),
    Cat.forestMap ws leg i s cs j = some e → ∀ kk g, e.1 ≠ .comp (.occ kk) g
  | .nil, _, _, h => by simp [PlusCatalogue.forestMap] at h
  | .cons t .nil, j, e, h => by
      simp only [PlusCatalogue.forestMap] at h
      exact treeMap_not_occComp s t j e h
  | .cons t (.cons t' rest), j, e, h => by
      simp only [PlusCatalogue.forestMap, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨dup, hdup, tj, -, rj, -, rfl⟩ := h
      simp only [PlusCatalogue.occAt, Option.map_eq_some_iff] at hdup
      obtain ⟨kd, -, rfl⟩ := hdup
      intro kk g e
      simp only [CExpr.comp.injEq] at e
      exact absurd e.1 (by simp [PlusCatalogue.wrapOcc])
end

variable (K : RecordKit) (legs : ℕ → Option (List Item × List Item)) (env : ℕ → Option (CExpr P.R.signature))

/-- **The local tensors of the expansion of a detached tree after its inclusion**: the equality tensor of one leg,
those of its tree, and the equality tensor of two legs. -/
theorem detached_tail_units (hlp : ∀ j o a, legPiece (leg i j o a) = true) {t : RTree} {w : ℕ}
    {cp : CExpr P.R.signature} (h : Cat.nodePlus ws leg K legs env i (.detached t w) = some cp) :
    ∃ (m : Letter) (k₁ k₂ : Fin P.R.signature.coupons) (tm : CExpr P.R.signature × ℕ),
      (K.detached t ws w).src = [m] ∧ Cat.eqOne (Cat.side m) = some k₁ ∧ Cat.eqTwo (Cat.side m) = some k₂ ∧
      Cat.treeMap ws leg i (Cat.side m) t 2 = some tm ∧
      ∀ x ∈ (wrapUnits cp).tail, x.1 = k₁ ∨ x.1 = k₂ ∨ x ∈ wrapUnits tm.1 := by
  simp only [PlusCatalogue.nodePlus] at h
  split at h
  · rename_i m hm
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨incl, hincl, one, hone, tm, htm, two, htwo, l, -, rfl⟩ := h
    simp only [PlusCatalogue.occAt, Option.map_eq_some_iff] at hincl hone htwo
    obtain ⟨ki, -, rfl⟩ := hincl
    obtain ⟨k₁, hk₁, rfl⟩ := hone
    obtain ⟨k₂, hk₂, rfl⟩ := htwo
    refine ⟨m, k₁, k₂, tm, hm, hk₁, hk₂, htm, ?_⟩
    rw [wrapUnits_wrapOcc_comp Cat ws (leg i 0) (hlp 0), List.tail_cons,
      wrapUnits_comp_of_not (fun k g e => by cases e), wrapUnits_tensor, wrapUnits_tensor,
      wrapUnits_comp_of_not (treeMap_not_occComp Cat ws _ t 2 tm htm), wrapUnits_wrapOcc Cat ws (leg i 1) (hlp 1),
      wrapUnits_comp_of_not (fun k g e => by cases e), wrapUnits_tensor, wrapUnits_tensor,
      wrapUnits_wrapOcc Cat ws (leg i tm.2) (hlp tm.2), wrapUnits_noOcc (noOccLeaves_crossLeft Cat ws _ _ _),
      wrapUnits_noOcc (noOccLeaves_idPorts Cat ws _)]
    intro x hx
    simp only [show ∀ p : ℕ × Bool, wrapUnits (CExpr.identity (S := P.R.signature) p) = [] from fun _ => rfl,
      List.mem_append, List.mem_singleton, List.not_mem_nil, or_false, false_or, List.nil_append,
      List.append_nil] at hx
    rcases hx with (rfl | hx) | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inr hx)
    · exact Or.inr (Or.inl rfl)
  · cases h

/-- **Every local tensor of a detached tree after its inclusion that is not forced carries a variable on every
output** with readers on the added legs, when the equality tensors are forced. -/
theorem detached_tail_flags (fc : Fin P.R.signature.coupons → Bool) (r : Record) (starts : ℕ → ℕ → ℕ → Bool)
    (hfcE : ∀ s k, (Cat.eqOne s = some k ∨ Cat.eqDup s = some k ∨ Cat.eqTwo s = some k) → fc k = true)
    {i : ℕ} {t : RTree} {w : ℕ} (hi : r.exprs.getD i (.cup 0) = .detached t w) {cp : CExpr P.R.signature}
    (h : Cat.nodePlus r.program (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.addStarts Cat K r starts)) K
      legs env i (.detached t w) = some cp) :
    ∀ u ∈ (wrapUnits cp).tail, fc u.1 = false → ∀ o < u.2.2.length, u.2.2.getD o false = true := by
  obtain ⟨m, k₁, k₂, tm, hm, hk₁, hk₂, htm, hx⟩ := detached_tail_units Cat r.program K legs env
    (fun j o a => legPiece_stdLegS Cat r.program _ _ i j o a) h
  intro u hu hfu
  rcases hx u hu with e | e | e
  · rw [e, hfcE _ k₁ (Or.inl hk₁)] at hfu; cases hfu
  · rw [e, hfcE _ k₂ (Or.inr (Or.inr hk₂))] at hfu; cases hfu
  · rcases treeMap_units Cat r.program (fun j o a => legPiece_stdLegS Cat r.program _ _ i j o a) _ t 2 tm htm
      (readoutLegsRead_addStarts Cat K r starts hi hm) u e with hd | hall
    · rw [hfcE _ u.1 (Or.inr (Or.inl hd))] at hfu; cases hfu
    · exact hall

end Rest

/-! ## The decoders against the listed readouts -/

section Align

variable (Ev : EvalData (P := P)) (K : RecordKit) (r : Record)

theorem decoderUnits_readsAt (lg : ℕ → Letter → CExpr P.R.signature) (hlg : ∀ o a, legPiece (lg o a) = true) :
    ∀ (o : ℕ) (w : Word), decoderUnits (Cat.readsAt ws lg o w) = []
  | _, [] => rfl
  | o, a :: rest => by
      have h := hlg o a
      simp only [PlusCatalogue.readsAt, decoderUnits, decoderUnits_readsAt lg hlg (o + 1) rest, List.append_nil]
      cases hl : lg o a <;> simp_all [legPiece, decoderUnits]

theorem decoderUnits_comp_of_not_select {f : CExpr P.R.signature} (g : CExpr P.R.signature)
    (hf : ∀ ls, f ≠ .select ls) : decoderUnits (.comp f g) = decoderUnits f ++ decoderUnits g := by
  cases f with
  | select ls => exact absurd rfl (hf ls)
  | _ => rfl

theorem decoderUnits_island (lg : ℕ → Letter → CExpr P.R.signature) (hlg : ∀ o a, legPiece (lg o a) = true)
    (e : ℕ × Bool) (w : Word) (l : ℕ) (a b : ℕ × Bool) (g : CExpr P.R.signature) :
    decoderUnits (.tensor (.identity e) (.comp (Cat.readsAt ws lg 0 w) (.comp (.table l a b) g))) = decoderUnits g := by
  have hns : ∀ ls, Cat.readsAt ws lg 0 w ≠ .select ls := by
    intro ls h
    cases w <;> simp [PlusCatalogue.readsAt] at h
  show decoderUnits (CExpr.identity e) ++ _ = _
  rw [decoderUnits_comp_of_not_select _ hns, decoderUnits_readsAt Cat ws lg hlg, decoderUnits_comp_table]
  rfl

/-- **The decoders of an island core read the listed readouts of `D⁺` with readers on the added legs at outputs
carrying a variable**, when they pair with them in order (`ReadsAlignedLen`, at the rest of the expansion after the
inclusion and the island core after the closure) and the equality tensors are forced. -/
theorem readsAligned_detached (fc : Fin P.R.signature.coupons → Bool) (starts : ℕ → ℕ → ℕ → Bool)
    (hfcE : ∀ s k, (Cat.eqOne s = some k ∨ Cat.eqDup s = some k ∨ Cat.eqTwo s = some k) → fc k = true)
    (hlen : ∀ (env : ℕ → Option (CExpr P.R.signature)) (i : ℕ) (t : RTree) (w : ℕ)
      (incl rest r₁ tcl core : CExpr P.R.signature), r.exprs.getD i (.cup 0) = .detached t w →
      Cat.nodePlus r.program (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.addStarts Cat K r starts)) K
        (r.exprLegs K) env i (.detached t w) = some (.comp incl rest) →
      evalIsland Cat Ev K (Cat.stdLegS r.program (Record.fwdOut Cat K r) starts) r i t w =
        some (.tensor (.identity (Cat.emptyAddr r.program, false)) (.comp r₁ (.comp tcl core))) →
      ReadsAlignedLen fc (wrapUnits rest) (decoderUnits core)) :
    ∀ i t w env c' cp, r.exprs.getD i (.cup 0) = .detached t w →
      evalIsland Cat Ev K (Cat.stdLegS r.program (Record.fwdOut Cat K r) starts) r i t w = some c' →
      Cat.nodePlus r.program (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.addStarts Cat K r starts)) K
        (r.exprLegs K) env i (.detached t w) = some cp →
      ReadsAligned fc (wrapUnits cp).tail (decoderUnits c') := by
  intro i t w env c' cp hi hc' hcp
  have hflags := detached_tail_flags Cat K (r.exprLegs K) env fc r starts hfcE hi hcp
  have hcp' := hcp
  simp only [PlusCatalogue.nodePlus] at hcp'
  split at hcp'
  · rename_i m hm
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hcp'
    obtain ⟨incl, hincl, one, -, tm, -, two, -, l, -, rfl⟩ := hcp'
    have hc'' := hc'
    simp only [evalIsland, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc''
    obtain ⟨sg, -, c, hcore, rfl⟩ := hc''
    simp only [islandCore, Option.map_eq_some_iff] at hcore
    obtain ⟨e, -, rfl⟩ := hcore
    have hl := hlen env i t w _ _ _ _ _ hi hcp hc'
    have hlp : ∀ o a, legPiece (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.addStarts Cat K r starts) i 0 o a)
        = true := fun o a => legPiece_stdLegS Cat r.program _ _ i 0 o a
    simp only [PlusCatalogue.occAt, Option.map_eq_some_iff] at hincl
    obtain ⟨ki, -, rfl⟩ := hincl
    rw [wrapUnits_wrapOcc_comp Cat r.program _ hlp, List.tail_cons]
    rw [decoderUnits_island Cat r.program (Cat.stdLegS r.program (Record.fwdOut Cat K r) starts i 0)
      (fun o a => legPiece_stdLegS Cat r.program _ _ i 0 o a)]
    rw [wrapUnits_wrapOcc_comp Cat r.program _ hlp, List.tail_cons] at hflags
    exact readsAligned_of_len fc hl hflags
  · cases hcp'

end Align

end SymPlGH.Paper.Section14Record

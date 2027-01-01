module

public import SymPlGH.Paper.Section14RecordMoveClearVertexInvStep

/-!
# The cups of the clearing of a vertex placed face by face (proof of Lemma 14.23, `Boxes`)

The clearing places the cups of every face in its content one after the other (`placeCups`), face after face
(`clearFaces`). On records: the cups of one face (`Record.cupSteps`) and of a run of faces (`Record.cupAll`). When
the cups of each face fit its content one after the other (`ChainFits`: each cut at an item boundary of the target
items with the earlier cups inserted), the invariants of the expressions and the forms are kept, each content gets the
target items with the cups inserted (`chainItems`) and the old value with the cups inserted (`insCups`), and two nodes
are written for each cup.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

/-- The cups of the face at the place `fi` placed one after the other, on records. -/
def Record.cupSteps (R : Record) (fi : ℕ) (cups : List (ℕ × ℕ)) : Record :=
  cups.foldl (fun R c => R.cupStep fi c) R

/-- **The cups fit one after the other**: each cup is the string of a node of the program on the listed letters,
and the items are cut at its letter at an item boundary, the items of the cup inserted there for the next. -/
def ChainFits (ws : WordProgram) (letters : List ℕ) : List Item → List (ℕ × ℕ) → Prop
  | _, [] => True
  | its, c :: cs => c.2 < ws.length ∧ MagicBlocks.OnWord letters (ws.word c.2) ∧
      ∃ sp, splitItems ws c.1 its = some sp ∧ ChainFits ws letters (sp.1 ++ [.node c.2 false, .node c.2 true] ++ sp.2) cs

/-- The items with the cups inserted one after the other. -/
def chainItems (ws : WordProgram) : List Item → List (ℕ × ℕ) → List Item
  | its, [] => its
  | its, c :: cs =>
    match splitItems ws c.1 its with
    | some sp => chainItems ws (sp.1 ++ [.node c.2 false, .node c.2 true] ++ sp.2) cs
    | none => its

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}

/-- **The cups of one face keep the invariants**, and give the content the items and the value with the cups
inserted. -/
theorem cupSteps_spec (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (M : MapClosure K.A.dim letters fun v => K.gen v.src v.tgt v.f) :
    ∀ (cups : List (ℕ × ℕ)) (R : Record) (fi : ℕ) (its : List Item), CupInv K Kt R → fi < R.faces.length →
      R.exprLegs K (R.cvFaceContent fi) = some ([], its) → ChainFits R.program letters its cups →
      CupInv K Kt (R.cupSteps fi cups) ∧ (R.cupSteps fi cups).program = R.program ∧
      (R.cupSteps fi cups).graph = R.graph ∧ (R.cupSteps fi cups).vertexTrees = R.vertexTrees ∧
      (R.cupSteps fi cups).stretches = R.stretches ∧ (R.cupSteps fi cups).q = R.q ∧
      (R.cupSteps fi cups).faces.map (fun f => (f.1, f.2.1)) = R.faces.map (fun f => (f.1, f.2.1)) ∧
      (∃ new : List ENode, (R.cupSteps fi cups).exprs = R.exprs ++ new ∧ new.length = 2 * cups.length) ∧
      (R.cupSteps fi cups).exprLegs K ((R.cupSteps fi cups).cvFaceContent fi) =
        some ([], chainItems R.program its cups) ∧
      nodeValue K (R.cupSteps fi cups) ((R.cupSteps fi cups).cvFaceContent fi) =
        insCups R.program cups (nodeValue K R (R.cvFaceContent fi)) ∧
      (∀ k, k ≠ fi → (R.cupSteps fi cups).cvFaceContent k = R.cvFaceContent k) ∧
      ∀ i < R.exprs.length, nodeValue K (R.cupSteps fi cups) i = nodeValue K R i ∧
        (R.cupSteps fi cups).exprLegs K i = R.exprLegs K i
  | [], R, fi, its, hI, _, hl, _ =>
    ⟨hI, rfl, rfl, rfl, rfl, rfl, rfl, ⟨[], by simp [Record.cupSteps], rfl⟩, hl, rfl, fun _ _ => rfl,
      fun _ _ => ⟨rfl, rfl⟩⟩
  | c :: cs, R, fi, its, hI, hfi, hl, hch => by
    obtain ⟨hp, hon, sp, hsp, hch'⟩ := hch
    have hfit : CupFits K R fi c := ⟨hp, its, sp, hl, hsp⟩
    have hI₁ := hI.cupStep hK hdim PL M hfi hfit hon
    obtain ⟨p₁, g₁, v₁, s₁, q₁, f₁, ⟨new₁, e₁, l₁⟩, c₁, o₁, x₁, n₁, old₁⟩ := cupStep_facts K hI hfi hl hsp
    have hfi₁ : fi < (R.cupStep fi c).faces.length := by
      have := congrArg List.length f₁; simp at this; omega
    have hl₁ : (R.cupStep fi c).exprLegs K ((R.cupStep fi c).cvFaceContent fi) =
        some ([], sp.1 ++ [.node c.2 false, .node c.2 true] ++ sp.2) := by rw [c₁, x₁]
    obtain ⟨I, P, G, V, S, Q, F, ⟨new, e, l⟩, X, N, O, OLD⟩ :=
      cupSteps_spec hK hdim PL M cs (R.cupStep fi c) fi _ hI₁ hfi₁ hl₁ (by rw [p₁]; exact hch')
    have hR : R.cupSteps fi (c :: cs) = (R.cupStep fi c).cupSteps fi cs := rfl
    rw [hR]
    refine ⟨I, P.trans p₁, G.trans g₁, V.trans v₁, S.trans s₁, Q.trans q₁, F.trans f₁,
      ⟨new₁ ++ new, by rw [e, e₁, List.append_assoc], by simp [l, l₁]; ring⟩, ?_, ?_, fun k hk => ?_, fun i hi => ?_⟩
    · rw [X, p₁]; simp [chainItems, hsp]
    · rw [N, c₁, n₁, p₁]; rfl
    · rw [O k hk, o₁ k hk]
    · have hi' : i < (R.cupStep fi c).exprs.length := by rw [e₁]; simp; omega
      obtain ⟨a, b⟩ := OLD i hi'
      obtain ⟨a', b'⟩ := old₁ i hi
      exact ⟨a.trans a', b.trans b'⟩

/-- The cups of the faces at the places `k, …, k + n - 1`, face after face. -/
def Record.cupAll (cupsOf : ℕ → List (ℕ × ℕ)) : Record → ℕ → ℕ → Record
  | R, _, 0 => R
  | R, k, n + 1 => Record.cupAll cupsOf (R.cupSteps k (cupsOf k)) (k + 1) n

/-- **The cups of a run of faces keep the invariants**, give each content its items and value with its cups
inserted, and write two nodes for each cup. -/
theorem cupAll_spec (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (M : MapClosure K.A.dim letters fun v => K.gen v.src v.tgt v.f) (cupsOf : ℕ → List (ℕ × ℕ))
    (its : ℕ → List Item) :
    ∀ (n : ℕ) (R : Record) (k : ℕ), CupInv K Kt R → k + n ≤ R.faces.length →
      (∀ i < n, R.exprLegs K (R.cvFaceContent (k + i)) = some ([], its (k + i)) ∧
        ChainFits R.program letters (its (k + i)) (cupsOf (k + i))) →
      CupInv K Kt (R.cupAll cupsOf k n) ∧ (R.cupAll cupsOf k n).program = R.program ∧
      (R.cupAll cupsOf k n).graph = R.graph ∧ (R.cupAll cupsOf k n).vertexTrees = R.vertexTrees ∧
      (R.cupAll cupsOf k n).stretches = R.stretches ∧ (R.cupAll cupsOf k n).q = R.q ∧
      (R.cupAll cupsOf k n).faces.map (fun f => (f.1, f.2.1)) = R.faces.map (fun f => (f.1, f.2.1)) ∧
      (∃ new : List ENode, (R.cupAll cupsOf k n).exprs = R.exprs ++ new ∧
        new.length = 2 * ((List.range n).map fun i => (cupsOf (k + i)).length).sum) ∧
      (∀ i < n, (R.cupAll cupsOf k n).exprLegs K ((R.cupAll cupsOf k n).cvFaceContent (k + i)) =
          some ([], chainItems R.program (its (k + i)) (cupsOf (k + i))) ∧
        nodeValue K (R.cupAll cupsOf k n) ((R.cupAll cupsOf k n).cvFaceContent (k + i)) =
          insCups R.program (cupsOf (k + i)) (nodeValue K R (R.cvFaceContent (k + i)))) ∧
      (∀ j, (j < k ∨ k + n ≤ j) → (R.cupAll cupsOf k n).cvFaceContent j = R.cvFaceContent j) ∧
      ∀ i < R.exprs.length, nodeValue K (R.cupAll cupsOf k n) i = nodeValue K R i ∧
        (R.cupAll cupsOf k n).exprLegs K i = R.exprLegs K i
  | 0, R, k, hI, _, _ =>
    ⟨hI, rfl, rfl, rfl, rfl, rfl, rfl, ⟨[], by simp [Record.cupAll], by simp⟩, fun i hi => absurd hi (by omega),
      fun _ _ => rfl, fun _ _ => ⟨rfl, rfl⟩⟩
  | n + 1, R, k, hI, hkn, hits => by
    obtain ⟨hl₀, hch₀⟩ := hits 0 (by omega)
    simp only [Nat.add_zero] at hl₀ hch₀
    obtain ⟨I₁, p₁, g₁, v₁, s₁, q₁, f₁, ⟨new₁, e₁, l₁⟩, x₁, n₁, o₁, old₁⟩ :=
      cupSteps_spec hK hdim PL M (cupsOf k) R k (its k) hI (by omega) hl₀ hch₀
    have hlen₁ : (R.cupSteps k (cupsOf k)).faces.length = R.faces.length := by
      have := congrArg List.length f₁; simpa using this
    have hits₁ : ∀ i < n, (R.cupSteps k (cupsOf k)).exprLegs K ((R.cupSteps k (cupsOf k)).cvFaceContent (k + 1 + i)) =
        some ([], its (k + 1 + i)) ∧
        ChainFits (R.cupSteps k (cupsOf k)).program letters (its (k + 1 + i)) (cupsOf (k + 1 + i)) := by
      intro i hi
      obtain ⟨hl, hch⟩ := hits (i + 1) (by omega)
      rw [show k + (i + 1) = k + 1 + i by omega] at hl hch
      have hlt : R.cvFaceContent (k + 1 + i) < R.exprs.length := by
        have := hI.faceContent_lt (fi := k + 1 + i) (by omega); exact this
      refine ⟨?_, by rw [p₁]; exact hch⟩
      rw [o₁ _ (by omega), (old₁ _ hlt).2, hl]
    obtain ⟨I, P, G, V, S, Q, F, ⟨new, e, l⟩, X, O, OLD⟩ :=
      cupAll_spec hK hdim PL M cupsOf its n (R.cupSteps k (cupsOf k)) (k + 1) I₁ (by omega) hits₁
    have hR : R.cupAll cupsOf k (n + 1) = (R.cupSteps k (cupsOf k)).cupAll cupsOf (k + 1) n := rfl
    rw [hR]
    refine ⟨I, P.trans p₁, G.trans g₁, V.trans v₁, S.trans s₁, Q.trans q₁, F.trans f₁,
      ⟨new₁ ++ new, by rw [e, e₁, List.append_assoc], ?_⟩, fun i hi => ?_, fun j hj => ?_, fun i hi => ?_⟩
    · rw [List.length_append, l, l₁, List.range_succ_eq_map, List.map_cons, List.map_map, List.sum_cons]
      have hm : (List.range n).map ((fun i => (cupsOf (k + i)).length) ∘ Nat.succ) =
          (List.range n).map (fun i => (cupsOf (k + 1 + i)).length) :=
        List.map_congr_left fun i _ => by simp only [Function.comp_apply, show k + (i + 1) = k + 1 + i by omega]
      rw [hm, Nat.add_zero]
      simp only [Nat.add_zero]; omega
    · rcases Nat.eq_zero_or_pos i with rfl | hi0
      · simp only [Nat.add_zero]
        rw [O k (.inl (by omega))]
        have hlt := (CupInv.faceContent_lt I₁ (fi := k) (by omega))
        refine ⟨by rw [(OLD _ hlt).2]; exact x₁, by rw [(OLD _ hlt).1]; exact n₁⟩
      · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
        obtain ⟨a, b⟩ := X i' (by omega)
        rw [show k + (i' + 1) = k + 1 + i' by omega, a, b, p₁, o₁ _ (by omega)]
        have hlt : R.cvFaceContent (k + 1 + i') < R.exprs.length := hI.faceContent_lt (by omega)
        rw [(old₁ _ hlt).1]
        exact ⟨rfl, rfl⟩
    · rw [O j (by omega), o₁ j (by omega)]
    · have hi' : i < (R.cupSteps k (cupsOf k)).exprs.length := by rw [e₁]; simp; omega
      obtain ⟨a, b⟩ := OLD i hi'
      obtain ⟨a', b'⟩ := old₁ i hi
      exact ⟨a.trans a', b.trans b'⟩

end SymPlGH.Paper.Section14Record

module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenStripRows
public import SymPlGH.Evaluation.Odd.Record.Even.EvenProbeEval

/-!
# Word subdivisions whose letters are read at their ports

Lemma 14.37 (the one-letter strip step
`T := (I_(L') ⊗ t ⊗ I_(Lᵛ)) (D ⊗ I_(Lᵛ)) (I_P ⊗ coev_L) : P → L' Y Lᵛ`; at a complete assignment the
row of the strip at `c` is computed from the row of the child at the
forced block by the updates of the letters, from the inside out; at a transport the dual word is bent out in the
one-letter step), Lemmas 13.25, 14.24 and 14.37.

The nested word subdivision of `EvenStripForm`, with the far and dual letters of a gate read at its port: at the letter
`a` and the port `P` the gate is `gate a P : portW P → [far a P] (portW P') [dualL a P]`, `P' = nextPort a P`. The bent
transport of a current is such a subdivision when the letters of the travelling word are read relative to the running
current Lemmas 13.25 and 14.24: a letter and its genuine dual beside the current are read at the
current. The letter updates
`stripE` and their stored values `stripMemo` read the letters only through the gate entries and the selected letters,
so they serve here unchanged.

At the lifts Lemmas 13.25 and 14.24 the child of a subdivision can be twisted: the level of a letter
read at a right lift
`ρ` reads the rest of the word at the left lift of its dual letter, and its far identity at the left lift of the rest
of its output and at the twist of the rest of the level. The letter updates at the lifts (`stripEL`) represent the probe
rows at the lifts of every subdivision nested at the lifts (`NestedL`: the levels of `nestStrip` around a child, with
the labels inside the labels and a property at every level), from the rules of the probe rows at the lifts
(`LiftedProbeRules`); over the datum the statements are the case of the trivial lifts.

* `lettersAt`, `stripOut`: the letters along a word, each read at the port before it, and the output word of a
  subdivision (`stripOut_eq`);
* `nestStrip`, `nestCLab`: the subdivision and the labels of its child;
* `stripLevel`, `NestedL`, `nestBottom`: a level of a subdivision, the subdivisions nested at the lifts and the right
  lift of their child; `NestedL.out_eq`, `NestedL.top_eq`, `NestedL.cons_child`: their output words, their top labels
  and the consistency of their children; `nestedL_nestStrip`: the subdivision is nested at the lifts, so the labels of
  its child are consistent (`consistent_nestCLab`) and carry its top label (`topLabel_nestStrip`);
* `stripSelT`, `letters_stripSelT`, `stripSelT_eq`: the output selected word of a subdivision over any reader counts;
* `StripBank`, `LevelBankL`: the banks of the levels, over the datum and at the lifts;
* `stripEL`, `stripEL_spec`: the letter updates at the lifts and their specification (Section 28);
* `stripE_spec_on`, `stripE_spec`: the specification of the letter updates over the datum (the trivial lifts), with
  the line letters required only along the word;
* `stripBank_of_bank`: the bank of the levels from a bank of the probe rows at bounded input words (Section 28).

With far and dual letters independent of the port these are the subdivision and the statements of `EvenStripForm`,
`EvenStripRows` and `EvenProbeBank`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.PortNest

open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} {α π : Type}

/-! ## The words -/

section Words

variable (far dualL : α → π → Fin R.letters) (nextPort : α → π → π)

/-- **The letters along a word**, each read at the port before it. -/
def lettersAt {β : Type} (f : α → π → β) : List α → π → List β
  | [], _ => []
  | a :: W, P => f a P :: lettersAt f W (nextPort a P)

/-- The letters at the ports of a word list have the length of the list. -/
theorem length_lettersAt {β : Type} (f : α → π → β) :
    ∀ (W : List α) (P : π), (lettersAt nextPort f W P).length = W.length
  | [], _ => rfl
  | _ :: W, P => by simp [lettersAt, length_lettersAt f W]

/-- Mapping `g` over the letters at the ports of `f` gives the letters at the ports of `g ∘ f`. -/
theorem lettersAt_map {β γ : Type} (f : α → π → β) (g : β → γ) :
    ∀ (W : List α) (P : π), (lettersAt nextPort f W P).map g = lettersAt nextPort (fun a Q => g (f a Q)) W P
  | [], _ => rfl
  | _ :: W, P => by simp [lettersAt, lettersAt_map f g W]

/-- **The output word of a word subdivision** on the word `W` at the port `P` around the inner output `Y`. -/
def stripOut : List α → π → List (Fin R.letters) → List (Fin R.letters)
  | [], _, Y => Y
  | a :: W, P, Y => [far a P] ++ (stripOut W (nextPort a P) Y ++ [dualL a P])

/-- The output of a strip as the letters at the ports followed by `Y`. -/
theorem stripOut_eq : ∀ (W : List α) (P : π) (Y : List (Fin R.letters)),
    stripOut far dualL nextPort W P Y =
      lettersAt nextPort far W P ++ (Y ++ (lettersAt nextPort dualL W P).reverse)
  | [], _, Y => by simp [stripOut, lettersAt]
  | a :: W, P, Y => by
      simp only [stripOut, lettersAt, stripOut_eq W (nextPort a P) Y, List.reverse_cons, List.cons_append,
        List.nil_append, List.append_assoc]

/-- The output of a strip has length `|W| + |Y| + |W|`. -/
theorem length_stripOut (W : List α) (P : π) (Y : List (Fin R.letters)) :
    (stripOut far dualL nextPort W P Y).length = W.length + (Y.length + W.length) := by
  rw [stripOut_eq]
  simp [length_lettersAt]

end Words

/-! ## The subdivision -/

section Exprs

variable (far dualL : α → π → Fin R.letters) (nextPort : α → π → π) {portW : π → List (Fin R.letters)}
  (gate : ∀ (a : α) (P : π), Expr R.signature (portW P) ([far a P] ++ (portW (nextPort a P) ++ [dualL a P])))

/-- **The nested word subdivision** around a map `C` of the inner port, the letters of each gate read at its port
(Lemma 14.37, letter by letter). -/
def nestStrip : (W : List α) → (P : π) → {Y : List (Fin R.letters)} →
    Expr R.signature (portW (innerPort nextPort W P)) Y → Expr R.signature (portW P) (stripOut far dualL nextPort W P Y)
  | [], _, _, C => C
  | a :: W, P, _, C => Expr.comp (gate a P)
      (Expr.tensor (Expr.id [far a P]) (Expr.tensor (nestStrip W (nextPort a P) C) (Expr.id [dualL a P])))

/-- The labels of the child inside the labels of a nested word subdivision. -/
def nestCLab {G : Type} {readers : Fin R.letters → ℕ} : ∀ (W : List α) (P : π) {Y : List (Fin R.letters)}
    (C : Expr R.signature (portW (innerPort nextPort W P)) Y),
    Expr.Labels G readers (nestStrip far dualL nextPort gate W P C) → Expr.Labels G readers C
  | [], _, _, _, ℓ => ℓ
  | a :: W, P, _, C, ℓ => nestCLab W (nextPort a P) C ℓ.2.2.2.2.2.1

end Exprs

/-! ## Subdivisions nested at the lifts -/

section Nested

variable {R₀ : RecordDatum L} (far dualL : α → π → Fin R₀.letters) (nextPort : α → π → π)
  {portW : π → List (Fin R₀.letters)}
  (gate : ∀ (a : α) (Q : π), Expr R₀.signature (portW Q) ([far a Q] ++ (portW (nextPort a Q) ++ [dualL a Q])))
  {H : Type} [Group H] (lift : Fin R₀.letters → H) {readers : Fin R₀.letters → ℕ}

/-- **A level of a word subdivision**: the gate of the letter `a` at the port `Q`, followed by the identities of its
far and dual letters around a map `N` of the next port. -/
abbrev stripLevel (a : α) (Q : π) {Z : List (Fin R₀.letters)} (N : Expr R₀.signature (portW (nextPort a Q)) Z) :
    Expr R₀.signature (portW Q) ([far a Q] ++ (Z ++ [dualL a Q])) :=
  Expr.comp (gate a Q) (Expr.tensor (Expr.id [far a Q]) (Expr.tensor N (Expr.id [dualL a Q])))

/-- **The right lift of the child of a word subdivision** read at the right lift `ρ`: `ρ` moved past the dual letters
of the word, from the outside in. -/
def nestBottom : List α → π → H → H
  | [], _, ρ => ρ
  | a :: W, Q, ρ => nestBottom W (nextPort a Q) (leftLift lift [dualL a Q] ρ)

/-- The bottom lift of a nest is the left lift of its dual letters. -/
theorem nestBottom_eq : ∀ (W : List α) (Q : π) (ρ : H),
    nestBottom dualL nextPort lift W Q ρ = leftLift lift (lettersAt nextPort dualL W Q).reverse ρ
  | [], _, ρ => by simp [nestBottom, lettersAt]
  | a :: W, Q, ρ => by
      rw [nestBottom, nestBottom_eq W (nextPort a Q), lettersAt, List.reverse_cons, leftLift_append]

/-- **A word subdivision nested at the lifts around a labelled child** (Lemma 14.37 letter by
letter; Lemmas 13.25 and 14.24),
every level carrying the property `Bk` at its right lift: the child at its right lift; or the level of a letter `a` at
the port `Q` and the right lift `ρ` around a subdivision of the rest of the word nested at the next port and at the
left lift of the dual letter, whose labels are those inside the labels of the level. -/
inductive NestedL (Bk : H → (a : α) → (Q : π) → {Z : List (Fin R₀.letters)} →
      (N : Expr R₀.signature (portW (nextPort a Q)) Z) →
      Expr.Labels R.Perms readers (stripLevel far dualL nextPort gate a Q N) → Prop)
    {Y : List (Fin R₀.letters)} :
    (W : List α) → (Q : π) → (C : Expr R₀.signature (portW (innerPort nextPort W Q)) Y) →
      Expr.Labels R.Perms readers C → H → {Z : List (Fin R₀.letters)} → (e : Expr R₀.signature (portW Q) Z) →
      Expr.Labels R.Perms readers e → Prop
  | nil (Q : π) (C : Expr R₀.signature (portW Q) Y) (ℓC : Expr.Labels R.Perms readers C) (ρ : H) :
      NestedL Bk [] Q C ℓC ρ C ℓC
  | cons (a : α) (W : List α) (Q : π) (C : Expr R₀.signature (portW (innerPort nextPort W (nextPort a Q))) Y)
      (ℓC : Expr.Labels R.Perms readers C) (ρ : H) {Z : List (Fin R₀.letters)}
      (N : Expr R₀.signature (portW (nextPort a Q)) Z)
      (ℓ : Expr.Labels R.Perms readers (stripLevel far dualL nextPort gate a Q N)) :
      NestedL Bk W (nextPort a Q) C ℓC (leftLift lift [dualL a Q] ρ) N ℓ.2.2.2.2.2.1 → Bk ρ a Q N ℓ →
      NestedL Bk (a :: W) Q C ℓC ρ (stripLevel far dualL nextPort gate a Q N) ℓ

variable {far dualL nextPort gate lift} in
/-- **The output word of a subdivision nested at the lifts** is the output word of its word around its child. -/
theorem NestedL.out_eq
    {Bk : H → (a : α) → (Q : π) → {Z : List (Fin R₀.letters)} → (N : Expr R₀.signature (portW (nextPort a Q)) Z) →
      Expr.Labels R.Perms readers (stripLevel far dualL nextPort gate a Q N) → Prop}
    {Y : List (Fin R₀.letters)} {W : List α} {Q : π} {C : Expr R₀.signature (portW (innerPort nextPort W Q)) Y}
    {ℓC : Expr.Labels R.Perms readers C} {ρ : H} {Z : List (Fin R₀.letters)} {e : Expr R₀.signature (portW Q) Z}
    {ℓ : Expr.Labels R.Perms readers e} (hN : NestedL far dualL nextPort gate lift Bk W Q C ℓC ρ e ℓ) :
    Z = stripOut far dualL nextPort W Q Y := by
  induction hN with
  | nil => rfl
  | cons a W Q C ℓC ρ N ℓ _ _ ih =>
      subst ih
      rfl

variable {far dualL nextPort gate lift} in
/-- **The top label of a subdivision nested at the lifts is that of its child** (Lemma 14.34 at the lifts), at labels
consistent at the lift, when the gates at the letters of the word, which satisfy `A`, have the top label `1`, the
identities carry the label `1`, the twists fix the label `1` and the twist `1` acts trivially. -/
theorem NestedL.top_eq {act : H → R.Perms → R.Perms}
    {Cons : H → ∀ {u v : List (Fin R₀.letters)} (e : Expr R₀.signature u v), Expr.Labels R.Perms readers e → Prop}
    (CR : LiftedConsRules lift act Cons) (hact1 : ∀ t, act t 1 = 1) (hact_one : ∀ g, act 1 g = g)
    (hconsId : ∀ ρ (w : List (Fin R₀.letters)) (g : R.Perms), Cons ρ (Expr.id w) g → g = 1) {A : α → Prop}
    (htop : ∀ a, A a → ∀ Q ρ (ℓg : Expr.Labels R.Perms readers (gate a Q)), Cons ρ (gate a Q) ℓg →
      Expr.top (gate a Q) ℓg = 1)
    {Bk : H → (a : α) → (Q : π) → {Z : List (Fin R₀.letters)} → (N : Expr R₀.signature (portW (nextPort a Q)) Z) →
      Expr.Labels R.Perms readers (stripLevel far dualL nextPort gate a Q N) → Prop}
    {Y : List (Fin R₀.letters)} {W : List α} {Q : π} {C : Expr R₀.signature (portW (innerPort nextPort W Q)) Y}
    {ℓC : Expr.Labels R.Perms readers C} {ρ : H} {Z : List (Fin R₀.letters)} {e : Expr R₀.signature (portW Q) Z}
    {ℓ : Expr.Labels R.Perms readers e} (hN : NestedL far dualL nextPort gate lift Bk W Q C ℓC ρ e ℓ) :
    (∀ a ∈ W, A a) → Cons ρ e ℓ → Expr.top e ℓ = Expr.top C ℓC := by
  induction hN with
  | nil => exact fun _ _ => rfl
  | cons a W Q C ℓC ρ N ℓ _ _ ih =>
      intro hW hc
      obtain ⟨hcG, hcT, e0⟩ := CR.cons_comp ρ _ _ ℓ hc
      obtain ⟨hcF, hcT', e1⟩ := CR.cons_tensor ρ _ _ ℓ.2.2 hcT
      obtain ⟨hcN, hcD, e2⟩ := CR.cons_tensor ρ _ _ ℓ.2.2.2.2 hcT'
      have e3 : ℓ.2.2.2.1 = 1 := hconsId _ _ _ hcF
      have e4 : ℓ.2.2.2.2.2.2 = 1 := hconsId _ _ _ hcD
      change ℓ.1 = _
      rw [e0, htop a (hW a List.mem_cons_self) Q ρ _ hcG, hact1, mul_one]
      change ℓ.2.2.1 = _
      rw [e1, nodeTwist_self, hact_one]
      change ℓ.2.2.2.1 * ℓ.2.2.2.2.1 = _
      rw [e3, one_mul, e2]
      change Expr.top N ℓ.2.2.2.2.2.1 * act _ ℓ.2.2.2.2.2.2 = _
      rw [e4, hact1, mul_one]
      exact ih (fun b hb => hW b (List.mem_cons_of_mem _ hb)) hcN

variable {far dualL nextPort gate lift} in
/-- **The child of a subdivision nested at the lifts is consistent at its right lift** when the subdivision is
consistent at its own (Lemma 14.34 at the lifts). -/
theorem NestedL.cons_child {act : H → R.Perms → R.Perms}
    {Cons : H → ∀ {u v : List (Fin R₀.letters)} (e : Expr R₀.signature u v), Expr.Labels R.Perms readers e → Prop}
    (CR : LiftedConsRules lift act Cons)
    {Bk : H → (a : α) → (Q : π) → {Z : List (Fin R₀.letters)} → (N : Expr R₀.signature (portW (nextPort a Q)) Z) →
      Expr.Labels R.Perms readers (stripLevel far dualL nextPort gate a Q N) → Prop}
    {Y : List (Fin R₀.letters)} {W : List α} {Q : π} {C : Expr R₀.signature (portW (innerPort nextPort W Q)) Y}
    {ℓC : Expr.Labels R.Perms readers C} {ρ : H} {Z : List (Fin R₀.letters)} {e : Expr R₀.signature (portW Q) Z}
    {ℓ : Expr.Labels R.Perms readers e} (hN : NestedL far dualL nextPort gate lift Bk W Q C ℓC ρ e ℓ) :
    Cons ρ e ℓ → Cons (nestBottom dualL nextPort lift W Q ρ) C ℓC := by
  induction hN with
  | nil => exact id
  | cons a W Q C ℓC ρ N ℓ _ _ ih =>
      exact fun hc => ih (CR.cons_tensor ρ _ _ _ (CR.cons_tensor ρ _ _ _ (CR.cons_comp ρ _ _ ℓ hc).2.1).2.1).1

/-- **The nested subdivision is nested at the lifts** around its child, with the labels inside its labels. -/
theorem nestedL_nestStrip : ∀ (W : List α) (Q : π) (ρ : H) {Y : List (Fin R₀.letters)}
    (C : Expr R₀.signature (portW (innerPort nextPort W Q)) Y)
    (ℓ : Expr.Labels R.Perms readers (nestStrip far dualL nextPort gate W Q C)),
    NestedL far dualL nextPort gate lift (fun _ _ _ _ _ _ => True) W Q C (nestCLab far dualL nextPort gate W Q C ℓ) ρ
      (nestStrip far dualL nextPort gate W Q C) ℓ
  | [], Q, ρ, _, C, ℓ => NestedL.nil Q C ℓ ρ
  | a :: W, Q, ρ, _, C, ℓ =>
      NestedL.cons a W Q C _ ρ (nestStrip far dualL nextPort gate W (nextPort a Q) C) ℓ
        (nestedL_nestStrip W (nextPort a Q) _ C ℓ.2.2.2.2.2.1) trivial

end Nested

/-! ## The labels of the child over the datum -/

section ExprsRT

variable (far dualL : α → π → Fin R.letters) (nextPort : α → π → π) {portW : π → List (Fin R.letters)}
  (gate : ∀ (a : α) (P : π), Expr R.signature (portW P) ([far a P] ++ (portW (nextPort a P) ++ [dualL a P])))

/-- **The child labels of a consistent nested subdivision are consistent** (the trivial lifts of
`NestedL.cons_child`). -/
theorem consistent_nestCLab (W : List α) (P : π) {Y : List (Fin R.letters)}
    (C : Expr R.signature (portW (innerPort nextPort W P)) Y)
    (ℓ : Expr.Labels R.Perms R.readerCount (nestStrip far dualL nextPort gate W P C))
    (hc : R.ConsistentNode laws (nestStrip far dualL nextPort gate W P C) ℓ) :
    R.ConsistentNode laws C (nestCLab far dualL nextPort gate W P C ℓ) :=
  (nestedL_nestStrip far dualL nextPort gate (fun _ => (1 : Unit)) W P () C ℓ).cons_child
    (liftedConsRules_datum (laws := laws)) hc

/-- **The top label of a consistent nested subdivision is that of its child**, when the gates at the letters of the
word, which satisfy `A`, have the top label `1` (the trivial lifts of `NestedL.top_eq`). -/
theorem topLabel_nestStrip {A : α → Prop}
    (htop : ∀ a, A a → ∀ Q (ℓg : Expr.Labels R.Perms R.readerCount (gate a Q)), R.ConsistentNode laws (gate a Q) ℓg →
      R.topLabel (gate a Q) ℓg = 1)
    (W : List α) (hW : ∀ a ∈ W, A a) (Q : π) {Y : List (Fin R.letters)}
    (C : Expr R.signature (portW (innerPort nextPort W Q)) Y)
    (ℓ : Expr.Labels R.Perms R.readerCount (nestStrip far dualL nextPort gate W Q C))
    (hc : R.ConsistentNode laws (nestStrip far dualL nextPort gate W Q C) ℓ) :
    R.topLabel (nestStrip far dualL nextPort gate W Q C) ℓ =
      R.topLabel C (nestCLab far dualL nextPort gate W Q C ℓ) := by
  rw [R.topLabel_eq_top, R.topLabel_eq_top]
  exact (nestedL_nestStrip far dualL nextPort gate (fun _ => (1 : Unit)) W Q () C ℓ).top_eq
    (liftedConsRules_datum (laws := laws)) (fun _ => rfl) (fun _ => rfl) (fun _ _ _ h => h)
    (fun a ha Q _ ℓg hcg => (R.topLabel_eq_top _ _).symm.trans (htop a ha Q ℓg hcg)) hW hc

end ExprsRT

/-! ## The selected output -/

section Sel

variable (far dualL : α → π → Fin R.letters) (nextPort : α → π → π)

/-- **The output selected word of a word subdivision**, over any reader counts (`stripSel`): the far selections, the
selected word of the child and the dual selections, the dual ones listed from the outside in. -/
def stripSelT {n : ℕ} {readers : Fin n → ℕ} : List (Σ a : Fin n, Fin (readers a)) →
    List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))
  | f :: fs, d :: ds, sC => [f] ++ (stripSelT fs ds sC ++ [d])
  | _, _, sC => sC

/-- The output selected word of a word subdivision is the far selections, the child's selected word and the dual
selections read from the inside out. -/
theorem stripSelT_eq {n : ℕ} {readers : Fin n → ℕ} : ∀ (fs ds sC : List (Σ a : Fin n, Fin (readers a))),
    fs.length = ds.length → stripSelT fs ds sC = fs ++ (sC ++ ds.reverse)
  | [], [], sC, _ => by simp [stripSelT]
  | f :: fs, d :: ds, sC, h => by
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      simp only [stripSelT, stripSelT_eq fs ds sC h, List.reverse_cons, List.cons_append, List.nil_append,
        List.append_assoc]
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h

/-- The output selected word of the datum is the one over its reader counts. -/
theorem stripSel_eq_stripSelT : ∀ (fs ds : List (Σ a : Fin R.letters, Fin (R.readerCount a))) (sC : SelWord R),
    stripSel fs ds sC = stripSelT fs ds sC
  | f :: fs, d :: ds, sC => congrArg (fun x => [f] ++ (x ++ [d])) (stripSel_eq_stripSelT fs ds sC)
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl

/-- The letters of the typed strip selection. -/
theorem letters_stripSelT {R₀ : RecordDatum L} (far dualL : α → π → Fin R₀.letters) {readers : Fin R₀.letters → ℕ} :
    ∀ (W : List α) (Q : π) (fs ds sC : List (Σ a : Fin R₀.letters, Fin (readers a))) (Y : List (Fin R₀.letters)),
      fs.map Sigma.fst = lettersAt nextPort far W Q → ds.map Sigma.fst = lettersAt nextPort dualL W Q →
      sC.map Sigma.fst = Y → (stripSelT fs ds sC).map Sigma.fst = stripOut far dualL nextPort W Q Y
  | [], Q, [], [], sC, Y, _, _, hC => hC
  | a :: W, Q, f :: fs, d :: ds, sC, Y, hf, hd, hC => by
      simp only [lettersAt, List.map_cons, List.cons.injEq] at hf hd
      simp only [stripSelT, stripOut, List.map_append, List.map_cons, List.map_nil, hf.1, hd.1,
        letters_stripSelT far dualL W (nextPort a Q) fs ds sC Y hf.2 hd.2 hC]
  | [], _, _ :: _, _, _, _, hf, _, _ => by simp [lettersAt] at hf
  | [], _, [], _ :: _, _, _, _, hd, _ => by simp [lettersAt] at hd
  | _ :: _, _, [], _, _, _, hf, _, _ => by simp [lettersAt] at hf
  | _ :: _, _, _ :: _, [], _, _, _, hd, _ => by simp [lettersAt] at hd

/-- The letters of the strip selection. -/
theorem letters_stripSel (W : List α) (Q : π) (fs ds : List (Σ a : Fin R.letters, Fin (R.readerCount a)))
    (sC : SelWord R) (Y : List (Fin R.letters)) (hf : fs.map Sigma.fst = lettersAt nextPort far W Q)
    (hd : ds.map Sigma.fst = lettersAt nextPort dualL W Q) (hC : sC.letters = Y) :
    SelWord.letters (stripSel fs ds sC) = stripOut far dualL nextPort W Q Y :=
  (congrArg (List.map Sigma.fst) (stripSel_eq_stripSelT fs ds sC)).trans
    (letters_stripSelT nextPort far dualL W Q fs ds sC Y hf hd hC)

/-- **The output selected word of a word subdivision has line letters** when its far and dual selections and the
selected word of the child do. -/
theorem isLine_stripSel :
    ∀ (fs ds : List (Σ a : Fin R.letters, Fin (R.readerCount a))) (sC : SelWord R),
      (∀ s ∈ fs, M.isLine s.1) → (∀ s ∈ ds, M.isLine s.1) → (∀ s ∈ sC, M.isLine s.1) →
      ∀ s ∈ stripSel fs ds sC, M.isLine s.1
  | f :: fs, d :: ds, sC, hf, hd, hC => by
      intro s hs
      simp only [stripSel, List.mem_append, List.mem_singleton] at hs
      rcases hs with hs | hs | hs
      · rw [hs]
        exact hf f List.mem_cons_self
      · exact isLine_stripSel fs ds sC (fun t ht => hf t (List.mem_cons_of_mem f ht))
          (fun t ht => hd t (List.mem_cons_of_mem d ht)) hC s hs
      · rw [hs]
        exact hd d List.mem_cons_self
  | [], _, _, _, _, hC => fun s hs => hC s (by simpa [stripSel] using hs)
  | _ :: _, [], _, _, _, hC => fun s hs => hC s (by simpa [stripSel] using hs)

/-- The selections whose letters are line letters. -/
theorem isLine_of_map_fst {fs : List (Σ a : Fin R.letters, Fin (R.readerCount a))} {u : List (Fin R.letters)}
    (hf : fs.map Sigma.fst = u) (hu : ∀ x ∈ u, M.isLine x) : ∀ s ∈ fs, M.isLine s.1 :=
  fun s hs => hu s.1 (hf ▸ List.mem_map_of_mem hs)

end Sel

/-! ## The bank of the levels -/

section Bank

variable (far dualL : α → π → Fin R.letters) (nextPort : α → π → π) {portW : π → List (Fin R.letters)}
  (gate : ∀ (a : α) (Q : π), Expr R.signature (portW Q) ([far a Q] ++ (portW (nextPort a Q) ++ [dualL a Q])))
  (ML : MultLines M hsize) (P : ProbeTables M hsize Λ val)

/-- **The bank of the levels of a word subdivision** (Lemma 14.37 on the enlarged ports of Lemma 14.37): at every
level, the probe rows of the nested subdivision and of the two tensor products of its letter update lie in the lines of
the tables, at every consistent labelling whose child labels are `ℓC`, every twist, every output selected word of line
letters and every column. -/
def StripBank {Y : List (Fin R.letters)} :
    ∀ (W : List α) (Q : π) (C : Expr R.signature (portW (innerPort nextPort W Q)) Y),
    Expr.Labels R.Perms R.readerCount C → Prop
  | [], _, _, _ => True
  | a :: W, Q, C, ℓC =>
      (∀ (ℓ : Expr.Labels R.Perms R.readerCount (nestStrip far dualL nextPort gate (a :: W) Q C)),
        R.ConsistentNode laws (nestStrip far dualL nextPort gate (a :: W) Q C) ℓ →
        nestCLab far dualL nextPort gate (a :: W) Q C ℓ = ℓC →
        (∀ (h : R.Perms) (sv : SelWord R) (ev : sv.letters = stripOut far dualL nextPort (a :: W) Q Y),
          (∀ s ∈ sv, M.isLine s.1) → ∀ c : Fin M.blocks,
            InLinesP P.rep (ML.prow (nestStrip far dualL nextPort gate (a :: W) Q C) ℓ h sv ev c)) ∧
        (∀ (sv : SelWord R) (ev : sv.letters = stripOut far dualL nextPort (a :: W) Q Y),
          (∀ s ∈ sv, M.isLine s.1) → ∀ c : Fin M.blocks,
            InLinesP P.rep (ML.prow (Expr.tensor (Expr.id [far a Q])
              (Expr.tensor (nestStrip far dualL nextPort gate W (nextPort a Q) C) (Expr.id [dualL a Q]))) ℓ.2.2 1 sv
                ev c)) ∧
        (∀ (sv : SelWord R) (ev : sv.letters = stripOut far dualL nextPort W (nextPort a Q) Y ++ [dualL a Q]),
          (∀ s ∈ sv, M.isLine s.1) → ∀ c : Fin M.blocks,
            InLinesP P.rep (ML.prow (Expr.tensor (nestStrip far dualL nextPort gate W (nextPort a Q) C)
              (Expr.id [dualL a Q])) ℓ.2.2.2.2 1 sv ev c))) ∧
      StripBank W (nextPort a Q) C ℓC

end Bank

/-! ## The letter updates at the lifts -/

section SpecL

variable {R₀ : RecordDatum L} (far dualL : α → π → Fin R₀.letters) (nextPort : α → π → π)
  {portW : π → List (Fin R₀.letters)}
  (gate : ∀ (a : α) (Q : π), Expr R₀.signature (portW Q) ([far a Q] ++ (portW (nextPort a Q) ++ [dualL a Q])))
  {H : Type} [Group H] {readers : Fin R₀.letters → ℕ} (lift : Fin R₀.letters → H)
  (tySel : List (Σ b : Fin R₀.letters, Fin (readers b)) → H → SelWord R)
  (prowL : H → ∀ {u v : List (Fin R₀.letters)} (e : Expr R₀.signature u v), Expr.Labels R.Perms readers e →
    R.Perms → H → ∀ tv : List (Σ b : Fin R₀.letters, Fin (readers b)), tv.map Sigma.fst = v → Fin M.blocks → M.PRow)
  (P : ProbeTables M hsize Λ val)

/-- **The bank of a level at the lifts** (Lemma 14.37 on the enlarged ports of Lemmas 13.25, 14.24 and 14.37): at
the right lift `ρ` of the level of the letter `a` at the port `Q` around `N`, at its labels, the probe rows at the
lifts of the level at every label and twist, and of the two tensor products of its letter update at the label and the
twist `1`, lie in the lines of the tables, at every output selected word whose typed selected word at its left lift is
of line letters and every column. -/
def LevelBankL (ρ : H) (a : α) (Q : π) {Z : List (Fin R₀.letters)} (N : Expr R₀.signature (portW (nextPort a Q)) Z)
    (ℓ : Expr.Labels R.Perms readers (stripLevel far dualL nextPort gate a Q N)) : Prop :=
  (∀ (h : R.Perms) (s : H) (tv : List (Σ b : Fin R₀.letters, Fin (readers b)))
      (ev : tv.map Sigma.fst = [far a Q] ++ (Z ++ [dualL a Q])),
      (∀ x ∈ tySel tv (leftLift lift ([far a Q] ++ (Z ++ [dualL a Q])) ρ), M.isLine x.1) → ∀ c : Fin M.blocks,
        InLinesP P.rep (prowL ρ (stripLevel far dualL nextPort gate a Q N) ℓ h s tv ev c)) ∧
    (∀ (tv : List (Σ b : Fin R₀.letters, Fin (readers b))) (ev : tv.map Sigma.fst = [far a Q] ++ (Z ++ [dualL a Q])),
      (∀ x ∈ tySel tv (leftLift lift ([far a Q] ++ (Z ++ [dualL a Q])) ρ), M.isLine x.1) → ∀ c : Fin M.blocks,
        InLinesP P.rep (prowL ρ (Expr.tensor (Expr.id [far a Q]) (Expr.tensor N (Expr.id [dualL a Q]))) ℓ.2.2 1 1 tv
          ev c)) ∧
    (∀ (tv : List (Σ b : Fin R₀.letters, Fin (readers b))) (ev : tv.map Sigma.fst = Z ++ [dualL a Q]),
      (∀ x ∈ tySel tv (leftLift lift (Z ++ [dualL a Q]) ρ), M.isLine x.1) → ∀ c : Fin M.blocks,
        InLinesP P.rep (prowL ρ (Expr.tensor N (Expr.id [dualL a Q])) ℓ.2.2.2.2 1 1 tv ev c))

variable (gateEL : α → π → H → R.Perms → H → P.LEntry)
  (idEL : (Σ b : Fin R₀.letters, Fin (readers b)) → R.Perms → H → H → Fin M.blocks → P.Entry)
  (xC : Fin M.blocks → P.Entry) (tC : R.Perms)

variable (portW) in
/-- **The probe entry of a nested word subdivision at the lifts** (Lemmas 13.25, 14.24 and 14.37): from the entries
`xC` of the child at every column, one update per letter from the inside out, at the right lift `ρ`, the label `h` and
the twist `s` of the level: the gate entry at `(ρ, h, s)`; the entry of the far identity at the left lift of the rest
of the output, with the label `tC` and the twist of the rest of the level; the level inside at the left lift of the
dual letter, at the label and the twist `1`; the entry of the dual identity at `(ρ, 1, 1)`. -/
def stripEL (Y : List (Fin R₀.letters)) : List α → π → List (Σ b : Fin R₀.letters, Fin (readers b)) →
    List (Σ b : Fin R₀.letters, Fin (readers b)) → H → R.Perms → H → Fin M.blocks → P.Entry
  | [], _, _, _, _, _, _, c => xC c
  | a :: W, Q, f :: fs, d :: ds, ρ, h, s, c =>
      P.compE (gateEL a Q ρ h s) (P.tensE (fun c₂ => idEL f tC
          (nodeTwist lift (portW (nextPort a Q) ++ [dualL a Q])
            (stripOut far dualL nextPort W (nextPort a Q) Y ++ [dualL a Q]) ρ)
          (leftLift lift (stripOut far dualL nextPort W (nextPort a Q) Y ++ [dualL a Q]) ρ) c₂)
        (P.tensE (fun c₁ => stripEL Y W (nextPort a Q) fs ds (leftLift lift [dualL a Q] ρ) 1 1 c₁)
          (idEL d 1 1 ρ c)))
  | _ :: _, _, _, _, _, _, _, _ => none

/-- The strip expression of a word list headed by `a`. -/
theorem stripEL_cons (Y : List (Fin R₀.letters)) (a : α) (W : List α) (Q : π)
    (f d : Σ b : Fin R₀.letters, Fin (readers b)) (fs ds : List (Σ b : Fin R₀.letters, Fin (readers b))) (ρ : H)
    (h : R.Perms) (s : H) (c : Fin M.blocks) :
    stripEL far dualL nextPort portW lift P gateEL idEL xC tC Y (a :: W) Q (f :: fs) (d :: ds) ρ h s c =
      P.compE (gateEL a Q ρ h s) (P.tensE (fun c₂ => idEL f tC
          (nodeTwist lift (portW (nextPort a Q) ++ [dualL a Q])
            (stripOut far dualL nextPort W (nextPort a Q) Y ++ [dualL a Q]) ρ)
          (leftLift lift (stripOut far dualL nextPort W (nextPort a Q) Y ++ [dualL a Q]) ρ) c₂)
        (P.tensE (fun c₁ => stripEL far dualL nextPort portW lift P gateEL idEL xC tC Y W (nextPort a Q) fs ds
          (leftLift lift [dualL a Q] ρ) 1 1 c₁) (idEL d 1 1 ρ c))) := rfl

/-- **The letter updates at the lifts represent the probe row at the lifts of a nested subdivision**
(Lemmas 13.25, 14.24 and 14.37): at a right lift `ρ`, a label `h` and a twist `s` (both `1` on the
empty word), at a port of the class
`portOK` of the word read through it, of length at most `K` (the port after each letter staying in the class of the
rest of the word and within the bound, `hport`), for a subdivision nested at the lifts with the banks of its levels and
labels consistent at `ρ`, from the entries `xC` of the child at the right lift of the child at the label and the twist
`1` at every column, when the twists fix the label `1` and the twist `1` acts trivially, the identities carry the label
`1`, the gates at the letters of the word (which satisfy `A`) have the top label `1`, the gate entries at the ports of
length at most `K` and the identity entries are correct at every lift, label and twist, and the typed selected word of
the output at its left lift is of line letters. -/
theorem stripEL_spec {act : H → R.Perms → R.Perms}
    {Cons : H → ∀ {u v : List (Fin R₀.letters)} (e : Expr R₀.signature u v), Expr.Labels R.Perms readers e → Prop}
    {ty : List (Fin R₀.letters) → H → List (Fin R.letters)}
    {lmatL : H → ∀ {u v : List (Fin R₀.letters)} (e : Expr R₀.signature u v), Expr.Labels R.Perms readers e →
      R.Perms → H → M.LMat}
    (PR : LiftedProbeRules hsize lift act Cons ty tySel prowL lmatL) (K : ℕ) (portOK : List α → π → Prop)
    (hport : ∀ a W Q, portOK (a :: W) Q → (portW Q).length ≤ K →
      portOK W (nextPort a Q) ∧ (portW (nextPort a Q)).length ≤ K) {A : α → Prop}
    (hact1 : ∀ t, act t 1 = 1) (hact_one : ∀ g, act 1 g = g)
    (hconsId : ∀ ρ (w : List (Fin R₀.letters)) (g : R.Perms), Cons ρ (Expr.id w) g → g = 1)
    (htop : ∀ a, A a → ∀ Q ρ (ℓg : Expr.Labels R.Perms readers (gate a Q)), Cons ρ (gate a Q) ℓg →
      Expr.top (gate a Q) ℓg = 1)
    (hgateE : ∀ a, A a → ∀ Q ρ h s (ℓg : Expr.Labels R.Perms readers (gate a Q)), (portW Q).length ≤ K →
      Cons ρ (gate a Q) ℓg →
      P.LRepresents (gateEL a Q ρ h s) (ty ([far a Q] ++ (portW (nextPort a Q) ++ [dualL a Q]))
        (leftLift lift ([far a Q] ++ (portW (nextPort a Q) ++ [dualL a Q])) ρ)) (lmatL ρ (gate a Q) ℓg h s))
    (hidE : ∀ (x : Σ b : Fin R₀.letters, Fin (readers b)) (t : R.Perms) (g ρ : H) (c : Fin M.blocks),
      P.Represents (idEL x t g ρ c) (prowL ρ (Expr.id [x.1]) 1 t g [x] rfl c))
    {Y : List (Fin R₀.letters)} (sC : List (Σ b : Fin R₀.letters, Fin (readers b))) (eC : sC.map Sigma.fst = Y)
    {W : List α} {Q : π} {C : Expr R₀.signature (portW (innerPort nextPort W Q)) Y}
    {ℓC : Expr.Labels R.Perms readers C} {ρ : H} {Z : List (Fin R₀.letters)} {e : Expr R₀.signature (portW Q) Z}
    {ℓ : Expr.Labels R.Perms readers e}
    (hN : NestedL far dualL nextPort gate lift (LevelBankL far dualL nextPort gate lift tySel prowL P) W Q C ℓC ρ e
      ℓ) :
    portOK W Q → (∀ a ∈ W, A a) → (portW Q).length ≤ K →
    (∀ c₁, P.Represents (xC c₁) (prowL (nestBottom dualL nextPort lift W Q ρ) C ℓC 1 1 sC eC c₁)) →
    Cons ρ e ℓ → ∀ (fs ds : List (Σ b : Fin R₀.letters, Fin (readers b))),
    fs.map Sigma.fst = lettersAt nextPort far W Q → ds.map Sigma.fst = lettersAt nextPort dualL W Q →
    ∀ (tv : List (Σ b : Fin R₀.letters, Fin (readers b))), tv = stripSelT fs ds sC →
    ∀ (ev : tv.map Sigma.fst = Z), (∀ x ∈ tySel tv (leftLift lift Z ρ), M.isLine x.1) →
    ∀ (h : R.Perms) (s : H), (W = [] → h = 1 ∧ s = 1) → ∀ c : Fin M.blocks,
    P.Represents (stripEL far dualL nextPort portW lift P gateEL idEL xC (Expr.top C ℓC) Y W Q fs ds ρ h s c)
      (prowL ρ e ℓ h s tv ev c) := by
  induction hN with
  | nil Q C ℓC ρ =>
      intro _ _ _ hxC _ fs ds hfs hds tv htv ev _ h s hh c
      subst htv
      obtain ⟨h1, s1⟩ := hh rfl
      subst h1 s1
      rcases fs with _ | ⟨_, _⟩
      · rcases ds with _ | ⟨_, _⟩
        · exact hxC c
        · simp [lettersAt] at hds
      · simp [lettersAt] at hfs
  | @cons a W Q C ℓC ρ Z' N ℓ hN' hbk IH =>
      have hZ : Z' = stripOut far dualL nextPort W (nextPort a Q) Y := hN'.out_eq
      subst hZ
      intro hOK hA hQ hxC hc fs ds hfs hds tv htv ev hl h s _ c
      subst htv
      rcases fs with _ | ⟨⟨fa, fi⟩, fs⟩
      · simp [lettersAt] at hfs
      rcases ds with _ | ⟨⟨da, di⟩, ds⟩
      · simp [lettersAt] at hds
      have hfs₀ := hfs
      have hds₀ := hds
      simp only [lettersAt, List.map_cons, List.cons.injEq] at hfs₀ hds₀
      obtain ⟨hfa, hfs'⟩ := hfs₀
      obtain ⟨hda, hds'⟩ := hds₀
      change fa = far a Q at hfa
      change da = dualL a Q at hda
      subst hfa hda
      let fS : Σ b : Fin R₀.letters, Fin (readers b) := ⟨far a Q, fi⟩
      let dS : Σ b : Fin R₀.letters, Fin (readers b) := ⟨dualL a Q, di⟩
      -- the consistency of the parts of the level
      obtain ⟨hcG, hcT, -⟩ := PR.cons_comp ρ _ _ ℓ hc
      obtain ⟨hcF, hcT', -⟩ := PR.cons_tensor ρ _ _ ℓ.2.2 hcT
      obtain ⟨hcN, hcD, e2⟩ := PR.cons_tensor ρ _ _ ℓ.2.2.2.2 hcT'
      have e3 : ℓ.2.2.2.1 = 1 := hconsId _ _ _ hcF
      have e4 : ℓ.2.2.2.2.2.2 = 1 := hconsId _ _ _ hcD
      have hAW : ∀ b ∈ W, A b := fun b hb => hA b (List.mem_cons_of_mem _ hb)
      obtain ⟨hOK', hQ'⟩ := hport a W Q hOK hQ
      -- the selected words of the parts and their typed selected words
      have hsN : (stripSelT fs ds sC).map Sigma.fst = stripOut far dualL nextPort W (nextPort a Q) Y :=
        letters_stripSelT nextPort far dualL W (nextPort a Q) fs ds sC Y hfs' hds' eC
      have ev₂ : (stripSelT fs ds sC ++ [dS]).map Sigma.fst =
          stripOut far dualL nextPort W (nextPort a Q) Y ++ [dualL a Q] := by
        simp only [List.map_append, hsN, List.map_cons, List.map_nil, dS]
      have hl' : ∀ x ∈ tySel ([fS] ++ (stripSelT fs ds sC ++ [dS]))
          (leftLift lift ([far a Q] ++ (stripOut far dualL nextPort W (nextPort a Q) Y ++ [dualL a Q])) ρ),
          M.isLine x.1 := hl
      rw [PR.tySel_tensorOut [fS] (stripSelT fs ds sC ++ [dS]) (v := [far a Q])
        (v' := stripOut far dualL nextPort W (nextPort a Q) Y ++ [dualL a Q]) rfl ρ] at hl'
      have hlF : ∀ x ∈ tySel [fS] (leftLift lift [far a Q]
          (leftLift lift (stripOut far dualL nextPort W (nextPort a Q) Y ++ [dualL a Q]) ρ)), M.isLine x.1 :=
        fun x hx => hl' x (List.mem_append_left _ hx)
      have hl₂ : ∀ x ∈ tySel (stripSelT fs ds sC ++ [dS])
          (leftLift lift (stripOut far dualL nextPort W (nextPort a Q) Y ++ [dualL a Q]) ρ), M.isLine x.1 :=
        fun x hx => hl' x (List.mem_append_right _ hx)
      have hl₂' := hl₂
      rw [PR.tySel_tensorOut (stripSelT fs ds sC) [dS] (v' := [dualL a Q]) hsN ρ] at hl₂'
      have hlN : ∀ x ∈ tySel (stripSelT fs ds sC) (leftLift lift (stripOut far dualL nextPort W (nextPort a Q) Y)
          (leftLift lift [dualL a Q] ρ)), M.isLine x.1 := fun x hx => hl₂' x (List.mem_append_left _ hx)
      have hlD : ∀ x ∈ tySel [dS] (leftLift lift [dualL a Q] ρ), M.isLine x.1 :=
        fun x hx => hl₂' x (List.mem_append_right _ hx)
      -- the label of the far identity is the top label of the child
      have htN : Expr.top (Expr.tensor N (Expr.id [dualL a Q])) ℓ.2.2.2.2 *
          act (nodeTwist lift (portW (nextPort a Q) ++ [dualL a Q])
            (stripOut far dualL nextPort W (nextPort a Q) Y ++ [dualL a Q]) ρ) 1 = Expr.top C ℓC := by
        rw [hact1, mul_one]
        change ℓ.2.2.2.2.1 = _
        rw [e2]
        change Expr.top N ℓ.2.2.2.2.2.1 * act _ ℓ.2.2.2.2.2.2 = _
        rw [e4, hact1, mul_one]
        exact hN'.top_eq PR.toLiftedConsRules hact1 hact_one hconsId htop hAW hcN
      have hidF : ∀ c', P.Represents (idEL fS (Expr.top C ℓC)
            (nodeTwist lift (portW (nextPort a Q) ++ [dualL a Q])
              (stripOut far dualL nextPort W (nextPort a Q) Y ++ [dualL a Q]) ρ)
            (leftLift lift (stripOut far dualL nextPort W (nextPort a Q) Y ++ [dualL a Q]) ρ) c')
          (prowL (leftLift lift (stripOut far dualL nextPort W (nextPort a Q) Y ++ [dualL a Q]) ρ)
            (Expr.id [far a Q]) ℓ.2.2.2.1
            (Expr.top (Expr.tensor N (Expr.id [dualL a Q])) ℓ.2.2.2.2 *
              act (nodeTwist lift (portW (nextPort a Q) ++ [dualL a Q])
                (stripOut far dualL nextPort W (nextPort a Q) Y ++ [dualL a Q]) ρ) 1)
            (nodeTwist lift (portW (nextPort a Q) ++ [dualL a Q])
              (stripOut far dualL nextPort W (nextPort a Q) Y ++ [dualL a Q]) ρ * 1) [fS] rfl c') := by
        intro c'
        rw [e3, htN, mul_one]
        exact hidE fS _ _ _ c'
      -- the level inside, at the left lift of the dual letter
      have IH' : ∀ c₁, P.Represents (stripEL far dualL nextPort portW lift P gateEL idEL xC (Expr.top C ℓC) Y W
            (nextPort a Q) fs ds (leftLift lift [dualL a Q] ρ) 1 1 c₁)
          (prowL (leftLift lift [dualL a Q] ρ) N ℓ.2.2.2.2.2.1
            (Expr.top (Expr.id [dualL a Q]) ℓ.2.2.2.2.2.2 * act (nodeTwist lift [dualL a Q] [dualL a Q] ρ) 1)
            (nodeTwist lift [dualL a Q] [dualL a Q] ρ * 1) (stripSelT fs ds sC) hsN c₁) := by
        intro c₁
        have key := IH hOK' hAW hQ' hxC hcN fs ds hfs' hds' _ rfl hsN hlN 1 1 (fun _ => ⟨rfl, rfl⟩) c₁
        simp only [hact1, nodeTwist_self, mul_one]
        rw [e4]
        exact key
      have hidD : ∀ c', P.Represents (idEL dS 1 1 ρ c')
          (prowL ρ (Expr.id [dualL a Q]) ℓ.2.2.2.2.2.2 1 1 [dS] rfl c') := by
        intro c'
        rw [e4]
        exact hidE dS 1 1 ρ c'
      have hinner := PR.tensE_prowL_spec P ρ N (Expr.id [dualL a Q]) ℓ.2.2.2.2 hcT' 1 1 (stripSelT fs ds sC)
        [dS] hsN rfl ev₂ hlN hlD c IH' (hidD c) (hbk.2.2 _ ev₂ hl₂ c)
      have houter := PR.tensE_prowL_spec P ρ (Expr.id [far a Q]) (Expr.tensor N (Expr.id [dualL a Q])) ℓ.2.2 hcT 1 1
        [fS] (stripSelT fs ds sC ++ [dS]) rfl ev₂ ev hlF hl₂ c hidF hinner (hbk.2.1 _ ev hl c)
      -- the composite step on the gate
      have key := PR.prow_comp ρ (gate a Q) (Expr.tensor (Expr.id [far a Q]) (Expr.tensor N (Expr.id [dualL a Q])))
        ℓ hc h s (stripSelT (⟨far a Q, fi⟩ :: fs) (⟨dualL a Q, di⟩ :: ds) sC) ev c
      have hbank₀ := hbk.1 h s _ ev hl c
      rw [key] at hbank₀
      rw [stripEL_cons, key]
      exact P.compE_spec (hgateE a (hA a List.mem_cons_self) Q ρ h s ℓ.2.1 hQ hcG) houter hbank₀

end SpecL

/-! ## The letter updates over the datum -/

section Spec

variable (far dualL : α → π → Fin R.letters) (nextPort : α → π → π) {portW : π → List (Fin R.letters)}
  (gate : ∀ (a : α) (Q : π), Expr R.signature (portW Q) ([far a Q] ++ (portW (nextPort a Q) ++ [dualL a Q])))
  (ML : MultLines M hsize) (P : ProbeTables M hsize Λ val)

variable (portW) in
/-- At the trivial lifts the letter updates at the lifts are the letter updates over the datum. -/
theorem stripEL_unit (gateE : α → π → R.Perms → P.LEntry)
    (idE : (Σ a : Fin R.letters, Fin (R.readerCount a)) → R.Perms → Fin M.blocks → P.Entry)
    (xC : Fin M.blocks → P.Entry) (tC : R.Perms) (Y : List (Fin R.letters)) :
    ∀ (W : List α) (Q : π) (fs ds : List (Σ a : Fin R.letters, Fin (R.readerCount a))) (ρ : Unit) (h : R.Perms)
      (s : Unit) (c : Fin M.blocks),
      stripEL far dualL nextPort portW (fun _ => (1 : Unit)) P (fun a Q _ h _ => gateE a Q h)
          (fun x t _ _ c => idE x t c) xC tC Y W Q fs ds ρ h s c =
        stripE nextPort P gateE idE xC tC W Q fs ds h c
  | [], _, _, _, _, _, _, _ => rfl
  | a :: W, Q, f :: fs, d :: ds, ρ, h, s, c => by
      rw [stripEL_cons, stripE_cons]
      exact congrArg (fun z => P.compE (gateE a Q h) (P.tensE (fun c₂ => idE f tC c₂) (P.tensE z (idE d 1 c))))
        (funext fun c₁ => stripEL_unit gateE idE xC tC Y W (nextPort a Q) fs ds _ 1 _ c₁)
  | _ :: _, _, [], _, _, _, _, _ => rfl
  | _ :: _, _, _ :: _, [], _, _, _, _ => rfl

/-- **The bank of the levels of a nested subdivision makes it nested at the trivial lifts with the banks of its
levels** (`StripBank`, `LevelBankL`), at every consistent labelling whose child labels are `ℓC`. -/
theorem nestedL_of_stripBank : ∀ (W : List α) (Q : π) {Y : List (Fin R.letters)}
    (C : Expr R.signature (portW (innerPort nextPort W Q)) Y) (ℓC : Expr.Labels R.Perms R.readerCount C),
    StripBank far dualL nextPort gate ML P W Q C ℓC →
    ∀ (ℓ : Expr.Labels R.Perms R.readerCount (nestStrip far dualL nextPort gate W Q C)),
    R.ConsistentNode laws (nestStrip far dualL nextPort gate W Q C) ℓ → nestCLab far dualL nextPort gate W Q C ℓ = ℓC →
    NestedL far dualL nextPort gate (fun _ => (1 : Unit))
      (LevelBankL far dualL nextPort gate (fun _ => (1 : Unit)) (fun tw _ => tw)
        (fun _ {_u _v} e ℓ h _ sv ev c => ML.prow e ℓ h sv ev c) P) W Q C ℓC ()
      (nestStrip far dualL nextPort gate W Q C) ℓ
  | [], Q, _, C, ℓC, _, ℓ, _, hℓ => by
      change ℓ = ℓC at hℓ
      cases hℓ
      exact NestedL.nil Q C _ ()
  | a :: W, Q, _, C, ℓC, hbank, ℓ, hc, hℓ =>
      NestedL.cons a W Q C ℓC () (nestStrip far dualL nextPort gate W (nextPort a Q) C) ℓ
        (nestedL_of_stripBank W (nextPort a Q) C ℓC hbank.2 ℓ.2.2.2.2.2.1 hc.2.1.2.1.1 hℓ)
        ⟨fun h _ tv ev hl c => (hbank.1 ℓ hc hℓ).1 h tv ev hl c, fun tv ev hl c => (hbank.1 ℓ hc hℓ).2.1 tv ev hl c,
          fun tv ev hl c => (hbank.1 ℓ hc hℓ).2.2 tv ev hl c⟩

variable (gateE : α → π → R.Perms → P.LEntry)
  (idE : (Σ a : Fin R.letters, Fin (R.readerCount a)) → R.Perms → Fin M.blocks → P.Entry)
  (xC : Fin M.blocks → P.Entry)

/-- **The letter updates represent the probe row of the nested subdivision** (Lemma 14.37): at a port of the
class `portOK` of the word read through it, of length at most `K`, the port after each letter staying in the class of
the rest of the word and within the bound (`hport`), from the entries of the child at the twist `1` at every column,
under the specifications of the gate entries at the letters of the word, which satisfy `A`, and the ports of length at
most `K` (the local matrices of the one-letter gates, of top label `1` at these letters) and of the identity entries
(the probe rows of the identities of one selected letter), the bank of the levels, and when the far and dual letters
along the word are line letters: the trivial lifts of `stripEL_spec`. -/
theorem stripE_spec_on (K : ℕ) (portOK : List α → π → Prop)
    (hport : ∀ a W Q, portOK (a :: W) Q → (portW Q).length ≤ K →
      portOK W (nextPort a Q) ∧ (portW (nextPort a Q)).length ≤ K) {A : α → Prop}
    (htop : ∀ a, A a → ∀ Q (ℓg : Expr.Labels R.Perms R.readerCount (gate a Q)), R.ConsistentNode laws (gate a Q) ℓg →
      R.topLabel (gate a Q) ℓg = 1)
    (hgateE : ∀ a, A a → ∀ Q h (ℓg : Expr.Labels R.Perms R.readerCount (gate a Q)), (portW Q).length ≤ K →
      R.ConsistentNode laws (gate a Q) ℓg →
      P.LRepresents (gateE a Q h) ([far a Q] ++ (portW (nextPort a Q) ++ [dualL a Q])) (ML.lmat (gate a Q) ℓg h))
    (hidE : ∀ (s : Σ a : Fin R.letters, Fin (R.readerCount a)) (t : R.Perms) (c : Fin M.blocks),
      P.Represents (idE s t c) (ML.prow (Expr.id [s.1]) 1 t [s] rfl c))
    {Y : List (Fin R.letters)} (sC : SelWord R) (eC : sC.letters = Y) (hlC : ∀ s ∈ sC, M.isLine s.1) :
    ∀ (W : List α) (Q : π) (C : Expr R.signature (portW (innerPort nextPort W Q)) Y)
      (ℓC : Expr.Labels R.Perms R.readerCount C), (∀ x ∈ lettersAt nextPort far W Q, M.isLine x) →
      (∀ x ∈ lettersAt nextPort dualL W Q, M.isLine x) → portOK W Q → (∀ a ∈ W, A a) → (portW Q).length ≤ K →
      StripBank far dualL nextPort gate ML P W Q C ℓC →
      (∀ c₁, P.Represents (xC c₁) (ML.prow C ℓC 1 sC eC c₁)) →
      ∀ (ℓ : Expr.Labels R.Perms R.readerCount (nestStrip far dualL nextPort gate W Q C)),
      R.ConsistentNode laws (nestStrip far dualL nextPort gate W Q C) ℓ →
      nestCLab far dualL nextPort gate W Q C ℓ = ℓC →
      ∀ (fs ds : List (Σ a : Fin R.letters, Fin (R.readerCount a)))
        (hfs : fs.map Sigma.fst = lettersAt nextPort far W Q) (hds : ds.map Sigma.fst = lettersAt nextPort dualL W Q)
        (h : R.Perms), (W = [] → h = 1) → ∀ c : Fin M.blocks,
      P.Represents (stripE nextPort P gateE idE xC (R.topLabel C ℓC) W Q fs ds h c)
        (ML.prow (nestStrip far dualL nextPort gate W Q C) ℓ h (stripSel fs ds sC)
          (letters_stripSel far dualL nextPort W Q fs ds sC Y hfs hds eC) c) := by
  intro W Q C ℓC hfar hdual hOK hA hQ hbank hxC ℓ hc hℓ fs ds hfs hds h hh c
  have hN := nestedL_of_stripBank far dualL nextPort gate ML P W Q C ℓC hbank ℓ hc hℓ
  have hline : ∀ x ∈ stripSel fs ds sC, M.isLine x.1 :=
    isLine_stripSel fs ds sC (isLine_of_map_fst hfs hfar) (isLine_of_map_fst hds hdual) hlC
  have key := stripEL_spec far dualL nextPort gate (fun _ => (1 : Unit)) (fun tw _ => tw)
    (fun _ {_u _v} e ℓ h _ sv ev c => ML.prow e ℓ h sv ev c) P (fun a Q _ h _ => gateE a Q h)
    (fun x t _ _ c => idE x t c) xC (liftedProbeRules_datum ML) K portOK hport (fun _ => rfl) (fun _ => rfl)
    (fun _ _ _ h => h) (fun a ha Q _ ℓg hcg => (R.topLabel_eq_top _ _).symm.trans (htop a ha Q ℓg hcg))
    (fun a ha Q _ h _ ℓg hQ hcg => hgateE a ha Q h ℓg hQ hcg) (fun x t _ _ c => hidE x t c) sC eC hN hOK hA hQ hxC
    hc fs ds hfs hds (stripSel fs ds sC) (stripSel_eq_stripSelT fs ds sC)
    (letters_stripSel far dualL nextPort W Q fs ds sC Y hfs hds eC) hline h () (fun hW => ⟨hh hW, rfl⟩) c
  rw [R.topLabel_eq_top, ← stripEL_unit far dualL nextPort portW P gateE idE xC (Expr.top C ℓC) Y W Q fs ds () h () c]
  exact key

/-- **The bank of the levels from a bank of the probe rows** (Lemma 14.37): a bank of the probe rows of every
expression with an input word of length at most `K + 2` gives the bank of the levels of every word subdivision at a
port of the class `portOK` of length at most `K`, the next ports keeping the class and the bound. -/
theorem stripBank_of_bank (K : ℕ) (portOK : List α → π → Prop)
    (hport : ∀ a W Q, portOK (a :: W) Q → (portW Q).length ≤ K →
      portOK W (nextPort a Q) ∧ (portW (nextPort a Q)).length ≤ K)
    (hbank : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v) (ℓ : Expr.Labels R.Perms R.readerCount e),
      u.length ≤ K + 2 → R.ConsistentNode laws e ℓ → ∀ (h : R.Perms) (sv : SelWord R) (ev : sv.letters = v),
      (∀ s ∈ sv, M.isLine s.1) → ∀ c : Fin M.blocks, InLinesP P.rep (ML.prow e ℓ h sv ev c)) :
    ∀ (W : List α) (Q : π) {Y : List (Fin R.letters)} (C : Expr R.signature (portW (innerPort nextPort W Q)) Y)
      (ℓC : Expr.Labels R.Perms R.readerCount C), portOK W Q → (portW Q).length ≤ K →
      StripBank far dualL nextPort gate ML P W Q C ℓC
  | [], _, _, _, _, _, _ => trivial
  | a :: W, Q, _, C, ℓC, hOK, hQ => by
      have hQ' := (hport a W Q hOK hQ).2
      refine ⟨fun ℓ hc _ => ⟨fun h sv ev hl c => hbank _ ℓ (by omega) hc h sv ev hl c,
        fun sv ev hl c => hbank _ ℓ.2.2 ?_ hc.2.1 1 sv ev hl c,
        fun sv ev hl c => hbank _ ℓ.2.2.2.2 ?_ hc.2.1.2.1 1 sv ev hl c⟩,
        stripBank_of_bank K portOK hport hbank W (nextPort a Q) C ℓC (hport a W Q hOK hQ).1 hQ'⟩
      · simp only [List.length_append, List.length_singleton]
        omega
      · simp only [List.length_append, List.length_singleton]
        omega

end Spec

end SymPlGH.Evaluation.Odd.Record.PortNest

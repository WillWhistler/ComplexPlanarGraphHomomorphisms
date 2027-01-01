module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenStripHandle
public import SymPlGH.Evaluation.Odd.Record.Even.EvenDecoSel

/-!
# The letter updates of a word subdivision over the decorated program

Lemma 14.37 (for every node of the decorated word the effect on a normalised incoming direction is stored as an
output direction, a representative of the fixed bank, and a ledger increment, memoised by node, true block, finite data
at its ends, orientation and accumulated member of `G`; a letter has a finite table, a concatenation passes the
intermediate block and direction and multiplies the increments, a zero stays zero, and the incoming ledger is used
once); at the lifts of the letters, Lemmas 13.25 and 14.24 (the block map, cup or strip update is cached by decorated
address, orientation, right lift, endpoint data and accumulated slot permutation).

The entry `stripE` of a word subdivision reads the entries of the child at one column only, and depends on the entry
there through a map that commutes with the ledgers. Such a map is stored as a finite value (`StripVal`): the column of
the child, the values at the undefined and the zero entry, and the value at every representative with the ledger `1`.

* `ProbeTables.scaleE`: an entry multiplied by a ledger; the composite and tensor steps commute with it.
* `applyE`, `applyVal`: the map of a stored value and its value at the entries of the child; `idVal` is the empty
  word, `letterVal` one letter (`applyVal_letterVal`), `compVal` a concatenation (`applyVal_compVal`).
* `PortNest.stripELF`: the letter updates at the lifts read at the left lift of the output of the child; the letter
  updates at the lifts `PortNest.stripEL` are these at the left lift of the output word of the child
  (`PortNest.stripEL_eq_stripELF`), and at the trivial lifts they are `stripE` (`PortNest.stripELF_unit`).
* `stripE_append`, `PortNest.stripELF_append`, `PortNest.stripEL_append`: the letter updates of a concatenation are
  those of the first part around those of the second, the second at the label and the twist `1`, at the lifts at the
  right lift of the second part (the right lift moved past the dual letters of the first part) and the first part at
  the left lift of the output of the second.
* `stripMemo`: the stored value of the subdivision along a node of the decorated program, by node, orientation,
  accumulated members, port, twist and column, a concatenation composing the values of its parts, a decoration
  multiplying the accumulated members, a dual flipping the orientation; `portMemo` the inner port along a node.
  `applyVal_stripMemo` proves that it gives the entry `stripE` of the subdivision on the word of the node.
* `stripMemoL`: the stored value at the lifts, also by right lift, left lift of the output of the child and twist,
  the lifts of the parts of a concatenation read off the permutations of the far word and of the reversed dual word
  along the nodes (`stripLiftsMemo`); `applyVal_stripMemoL` proves that it gives `PortNest.stripELF`. Over the datum
  `stripMemo` is `stripMemoL` at the trivial lifts (`stripMemo_eq_unit`).
* `stripSH_eq_memo`: the strip handle is the stored value of its node applied to the entries of the child, when the
  oracle value at the strip coupon carries the far and dual selections of the node.
* `portSelMemo`: the selected inner port along a node (`portSelMemo_spec`: the selected inner port `innerPortSel` of the
  travelling word of the node), the middle part of the output selected word of a strip coupon; it is `portMemo` at
  the selected words (`portSelMemo_eq_portMemo`).
* `stripSHD`: the strip handle over the decorated program, reading the node `(j, b)` and the accumulated members from
  the oracle value at the strip coupon; `stripSHD_eq` identifies it with `stripSH`, and `ProbeHyps.toDeco` carries the
  hypotheses of the probe evaluator from `stripSH` to `stripSHD`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (DecoProgram DecoNode DecoLetter DecoWord Letter)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} {α π : Type}

namespace ProbeTables

variable (P : ProbeTables M hsize Λ val)

/-- **An entry multiplied by a ledger.** -/
def scaleE (g : Λ) : P.Entry → P.Entry
  | some (some (g', r)) => some (some (g * g', r))
  | x => x

/-- An entry that is undefined or zero. -/
abbrev IsConst (x : P.Entry) : Prop := x = none ∨ x = some none

variable {P}

/-- Scaling a constant entry leaves it unchanged. -/
theorem scaleE_const {x : P.Entry} (hx : P.IsConst x) (g : Λ) : P.scaleE g x = x := by
  rcases hx with rfl | rfl <;> rfl

/-- Scaling an entry twice is scaling by the product. -/
theorem scaleE_mul (g g' : Λ) (x : P.Entry) : P.scaleE g (P.scaleE g' x) = P.scaleE (g * g') x := by
  rcases x with _ | _ | ⟨g'', r⟩
  · rfl
  · rfl
  · simp only [scaleE, mul_assoc]

/-- Scaling the unit line entry of `r` by `g` gives the line entry of `r` with coefficient `g`. -/
theorem scaleE_one_unit (g : Λ) (r : Fin P.n) : P.scaleE g (some (some (1, r))) = some (some (g, r)) := by
  simp only [scaleE, mul_one]

variable (P)

/-- **The composite step commutes with the ledgers of its second entry.** -/
theorem compE_scaleE (x : P.LEntry) (y : P.Entry) (g : Λ) : P.compE x (P.scaleE g y) = P.scaleE g (P.compE x y) := by
  rcases x with _ | _ | ⟨g₁, a⟩
  · rcases y with _ | _ | ⟨g₂, r⟩ <;> rfl
  · rcases y with _ | _ | ⟨g₂, r⟩ <;> rfl
  · rcases y with _ | _ | ⟨g₂, r⟩
    · rfl
    · rfl
    · simp only [scaleE, compE]
      rcases P.comp a r with _ | _ | ⟨g₃, r'⟩
      · rfl
      · rfl
      · simp only [mul_assoc, mul_left_comm g₁ g]

/-- **The tensor step commutes with the ledgers of its second entry.** -/
theorem tensE_scaleE_right (x : Fin M.blocks → P.Entry) (y : P.Entry) (g : Λ) :
    P.tensE x (P.scaleE g y) = P.scaleE g (P.tensE x y) := by
  rcases y with _ | _ | ⟨g₂, r'⟩
  · rfl
  · rfl
  · simp only [scaleE, tensE]
    rcases x (P.outLeft r') with _ | _ | ⟨g₁, r⟩
    · rfl
    · rfl
    · simp only
      rcases P.tens r r' with _ | _ | ⟨g₃, r''⟩
      · rfl
      · rfl
      · simp only [mul_assoc, mul_left_comm g₁ g]

/-- **The tensor step commutes with the ledgers of its first entries.** -/
theorem tensE_scaleE_left (x : Fin M.blocks → P.Entry) (y : P.Entry) (g : Λ) :
    P.tensE (fun c => P.scaleE g (x c)) y = P.scaleE g (P.tensE x y) := by
  rcases y with _ | _ | ⟨g₂, r'⟩
  · rfl
  · rfl
  · simp only [tensE]
    rcases x (P.outLeft r') with _ | _ | ⟨g₁, r⟩
    · rfl
    · rfl
    · simp only [scaleE]
      rcases P.tens r r' with _ | _ | ⟨g₃, r''⟩
      · rfl
      · rfl
      · simp only [mul_assoc]

/-- The composition entry of a constant entry is constant. -/
theorem compE_const {x : P.LEntry} {y : P.Entry} (hy : P.IsConst y) : P.IsConst (P.compE x y) := by
  rcases hy with rfl | rfl <;> rcases x with _ | _ | ⟨g₁, a⟩
  all_goals first | exact Or.inl rfl | exact Or.inr rfl

/-- The tensor entry with a constant right entry is constant. -/
theorem tensE_const (x : Fin M.blocks → P.Entry) {y : P.Entry} (hy : P.IsConst y) : P.IsConst (P.tensE x y) := by
  rcases hy with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The tensor entry with a constant column of entries on the left is constant. -/
theorem tensE_const_left {e : P.Entry} (he : P.IsConst e) (y : P.Entry) : P.IsConst (P.tensE (fun _ => e) y) := by
  rcases y with _ | _ | ⟨g₂, r'⟩
  · exact Or.inl rfl
  · exact Or.inr rfl
  · rcases he with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl

/-- The tensor step reads its first entries at the left output block of the representative of the second only. -/
theorem tensE_some (x : Fin M.blocks → P.Entry) (g₂ : Λ) (r' : Fin P.n) :
    P.tensE x (some (some (g₂, r'))) = P.tensE (fun _ => x (P.outLeft r')) (some (some (g₂, r'))) := rfl

end ProbeTables

section Values

variable (P : ProbeTables M hsize Λ val)

/-- **The stored value of a map on the entries of a child read at one column**: the column, the values at the undefined
and the zero entry, and the value at every representative with the ledger `1`. -/
abbrev StripVal := Fin M.blocks × P.Entry × P.Entry × (Fin P.n → P.Entry)

/-- The map on the entries of a stored value, the ledger of the entry multiplied in. -/
def applyE (v : StripVal P) : P.Entry → P.Entry
  | none => v.2.1
  | some none => v.2.2.1
  | some (some (g, r)) => P.scaleE g (v.2.2.2 r)

/-- **The value of a stored value at the entries of the child**, read at its column. -/
def applyVal (v : StripVal P) (xC : Fin M.blocks → P.Entry) : P.Entry := applyE P v (xC v.1)

/-- The stored value of the identity at the column `c`. -/
def idVal (c : Fin M.blocks) : StripVal P := (c, none, some none, fun r => some (some (1, r)))

/-- **The stored value of a concatenation**: the outer value applied to the inner one, the inner value taken at the
column of the outer one. -/
def compVal (v₁ v₂ : StripVal P) : StripVal P :=
  (v₂.1, applyE P v₁ v₂.2.1, applyE P v₁ v₂.2.2.1, fun r => applyE P v₁ (v₂.2.2.2 r))

/-- A stored value whose values at the undefined and the zero entry are undefined or zero. -/
abbrev ValOK (v : StripVal P) : Prop := P.IsConst v.2.1 ∧ P.IsConst v.2.2.1

variable {P}

/-- Applying a well-formed strip value commutes with scaling. -/
theorem applyE_scaleE {v : StripVal P} (hv : ValOK P v) (g : Λ) (x : P.Entry) :
    applyE P v (P.scaleE g x) = P.scaleE g (applyE P v x) := by
  rcases x with _ | _ | ⟨g', r⟩
  · exact (ProbeTables.scaleE_const hv.1 g).symm
  · exact (ProbeTables.scaleE_const hv.2 g).symm
  · change P.scaleE (g * g') (v.2.2.2 r) = P.scaleE g (P.scaleE g' (v.2.2.2 r))
    rw [ProbeTables.scaleE_mul]

/-- Applying a well-formed strip value to a constant entry gives a constant entry. -/
theorem applyE_const {v : StripVal P} (hv : ValOK P v) {x : P.Entry} (hx : P.IsConst x) : P.IsConst (applyE P v x) := by
  rcases hx with rfl | rfl
  · exact hv.1
  · exact hv.2

/-- The identity strip value at `c` reads the entry of the column at `c`. -/
theorem applyVal_idVal (c : Fin M.blocks) (xC : Fin M.blocks → P.Entry) : applyVal P (idVal P c) xC = xC c := by
  unfold applyVal idVal
  rcases xC c with _ | _ | ⟨g, r⟩
  · rfl
  · rfl
  · exact ProbeTables.scaleE_one_unit g r

/-- The identity strip value is well formed. -/
theorem idVal_ok (c : Fin M.blocks) : ValOK P (idVal P c) := ⟨Or.inl rfl, Or.inr rfl⟩

/-- Applying the composite of two strip values is applying the second and then the first. -/
theorem applyE_compVal {v₁ v₂ : StripVal P} (hv₁ : ValOK P v₁) (x : P.Entry) :
    applyE P (compVal P v₁ v₂) x = applyE P v₁ (applyE P v₂ x) := by
  rcases x with _ | _ | ⟨g, r⟩
  · rfl
  · rfl
  · simp only [applyE, compVal]
    exact (applyE_scaleE hv₁ g _).symm

/-- **The value of a concatenation** is the outer value at the entries of the inner one. -/
theorem applyVal_compVal {v₁ v₂ : StripVal P} (hv₁ : ValOK P v₁) (xC : Fin M.blocks → P.Entry) :
    applyVal P (compVal P v₁ v₂) xC = applyE P v₁ (applyVal P v₂ xC) :=
  applyE_compVal hv₁ (xC v₂.1)

/-- The composite of two well-formed strip values is well formed. -/
theorem compVal_ok {v₁ v₂ : StripVal P} (hv₁ : ValOK P v₁) (hv₂ : ValOK P v₂) : ValOK P (compVal P v₁ v₂) :=
  ⟨applyE_const hv₁ hv₂.1, applyE_const hv₁ hv₂.2⟩

variable (P) in
/-- **The stored value of a local entry at the column `c`**: the composite step of the local entry with the entry of the
child there. -/
def compLVal (a : P.LEntry) (c : Fin M.blocks) : StripVal P :=
  (c, P.compE a none, P.compE a (some none), fun r => P.compE a (some (some (1, r))))

/-- **The value of the stored value of a local entry** is its composite step with the entry of the child. -/
theorem applyVal_compLVal (a : P.LEntry) (c : Fin M.blocks) (xC : Fin M.blocks → P.Entry) :
    applyVal P (compLVal P a c) xC = P.compE a (xC c) := by
  unfold applyVal compLVal
  rcases xC c with _ | _ | ⟨g, r⟩
  · rfl
  · rfl
  · simp only [applyE]
    rw [← P.compE_scaleE, ProbeTables.scaleE_one_unit]

end Values

/-! ## The letter updates at the lifts, read at the left lift of the child -/

namespace PortNest

section LettersF

variable {R₀ : RecordDatum L} (far dualL : α → π → Fin R₀.letters) (nextPort : α → π → π)
  (portW : π → List (Fin R₀.letters)) {H : Type} [Group H] {readers : Fin R₀.letters → ℕ}
  (lift : Fin R₀.letters → H) (P : ProbeTables M hsize Λ val)
  (gateEL : α → π → H → R.Perms → H → P.LEntry)
  (idEL : (Σ b : Fin R₀.letters, Fin (readers b)) → R.Perms → H → H → Fin M.blocks → P.Entry)
  (xC : Fin M.blocks → P.Entry) (tC : R.Perms)

/-- **The letter updates at the lifts read at the left lift `lam` of the output of the child**
(Lemmas 13.25, 14.24 and 14.37): as `stripEL`, the far identity of a letter read at the left lift of
the far letters inside it and of the
output of the child, `lam` moved past those far letters, and at the twist of the rest of the level, the inverse of that
lift times the left lift of the next port followed by the dual letter. -/
def stripELF : List α → π → List (Σ b : Fin R₀.letters, Fin (readers b)) →
    List (Σ b : Fin R₀.letters, Fin (readers b)) → H → H → R.Perms → H → Fin M.blocks → P.Entry
  | [], _, _, _, _, _, _, _, c => xC c
  | a :: W, Q, f :: fs, d :: ds, lam, ρ, h, s, c =>
      P.compE (gateEL a Q ρ h s) (P.tensE (fun c₂ => idEL f tC
          ((leftLift lift (lettersAt nextPort far W (nextPort a Q)) lam)⁻¹ *
            leftLift lift (portW (nextPort a Q) ++ [dualL a Q]) ρ)
          (leftLift lift (lettersAt nextPort far W (nextPort a Q)) lam) c₂)
        (P.tensE (fun c₁ => stripELF W (nextPort a Q) fs ds lam (leftLift lift [dualL a Q] ρ) 1 1 c₁)
          (idEL d 1 1 ρ c)))
  | _ :: _, _, _, _, _, _, _, _, _ => none

/-- The entry at the lifts of a word subdivision of `a :: W`: the gate of the first letter composed with the tensor of
the entry of the rest at the next port. -/
theorem stripELF_cons (a : α) (W : List α) (Q : π) (f d : Σ b : Fin R₀.letters, Fin (readers b))
    (fs ds : List (Σ b : Fin R₀.letters, Fin (readers b))) (lam ρ : H) (h : R.Perms) (s : H) (c : Fin M.blocks) :
    stripELF far dualL nextPort portW lift P gateEL idEL xC tC (a :: W) Q (f :: fs) (d :: ds) lam ρ h s c =
      P.compE (gateEL a Q ρ h s) (P.tensE (fun c₂ => idEL f tC
          ((leftLift lift (lettersAt nextPort far W (nextPort a Q)) lam)⁻¹ *
            leftLift lift (portW (nextPort a Q) ++ [dualL a Q]) ρ)
          (leftLift lift (lettersAt nextPort far W (nextPort a Q)) lam) c₂)
        (P.tensE (fun c₁ => stripELF far dualL nextPort portW lift P gateEL idEL xC tC W (nextPort a Q) fs ds lam
          (leftLift lift [dualL a Q] ρ) 1 1 c₁) (idEL d 1 1 ρ c))) := rfl

/-- The letters along a concatenation are those along the first part, then those along the second from the inner port
of the first. -/
theorem lettersAt_append {β : Type} (f : α → π → β) : ∀ (W₁ W₂ : List α) (Q : π),
    lettersAt nextPort f (W₁ ++ W₂) Q = lettersAt nextPort f W₁ Q ++ lettersAt nextPort f W₂ (innerPort nextPort W₁ Q)
  | [], _, _ => rfl
  | a :: W₁, W₂, Q => by
      simp only [List.cons_append, lettersAt, lettersAt_append f W₁ W₂ (nextPort a Q)]
      rfl

/-- **The left lift of the output of a subdivision** is the left lift of the output of its child moved past its far
letters. -/
theorem leftLift_stripOut (Y : List (Fin R₀.letters)) (W : List α) (Q : π) (ρ : H) :
    leftLift lift (stripOut far dualL nextPort W Q Y) ρ =
      leftLift lift (lettersAt nextPort far W Q) (leftLift lift Y (nestBottom dualL nextPort lift W Q ρ)) := by
  rw [stripOut_eq, leftLift_append, leftLift_append, nestBottom_eq]

/-- **The letter updates at the lifts are those read at the left lift of the output of the child**
(Lemmas 13.25 and 14.24): the left lift of the rest of the output of a level is the left lift of the
output of the child moved past the
far letters inside the level. -/
theorem stripEL_eq_stripELF (Y : List (Fin R₀.letters)) : ∀ (W : List α) (Q : π)
    (fs ds : List (Σ b : Fin R₀.letters, Fin (readers b))) (ρ : H) (h : R.Perms) (s : H) (c : Fin M.blocks),
    stripEL far dualL nextPort portW lift P gateEL idEL xC tC Y W Q fs ds ρ h s c =
      stripELF far dualL nextPort portW lift P gateEL idEL xC tC W Q fs ds
        (leftLift lift Y (nestBottom dualL nextPort lift W Q ρ)) ρ h s c
  | [], _, _, _, _, _, _, _ => rfl
  | a :: W, Q, f :: fs, d :: ds, ρ, h, s, c => by
      have hF : leftLift lift (stripOut far dualL nextPort W (nextPort a Q) Y ++ [dualL a Q]) ρ =
          leftLift lift (lettersAt nextPort far W (nextPort a Q))
            (leftLift lift Y (nestBottom dualL nextPort lift (a :: W) Q ρ)) := by
        rw [leftLift_append, leftLift_stripOut]
        rfl
      have IH : ∀ c₁, stripEL far dualL nextPort portW lift P gateEL idEL xC tC Y W (nextPort a Q) fs ds
          (leftLift lift [dualL a Q] ρ) 1 1 c₁ =
            stripELF far dualL nextPort portW lift P gateEL idEL xC tC W (nextPort a Q) fs ds
              (leftLift lift Y (nestBottom dualL nextPort lift (a :: W) Q ρ)) (leftLift lift [dualL a Q] ρ) 1 1 c₁ :=
        fun c₁ => stripEL_eq_stripELF Y W (nextPort a Q) fs ds (leftLift lift [dualL a Q] ρ) 1 1 c₁
      rw [stripEL_cons, stripELF_cons, ← hF]
      simp only [IH]
      rfl
  | _ :: _, _, [], _, _, _, _, _ => rfl
  | _ :: _, _, _ :: _, [], _, _, _, _ => rfl

/-- **The letter updates at the lifts of a concatenation** (Lemma 14.37: a concatenation passes the intermediate block
and direction and multiplies the increments; Lemmas 13.25 and 14.24): those of the first part around those of the
second, the second at the inner port of the first part, at the right lift moved past the dual letters of the first part
and at the label and the twist `1`, the first part at the left lift of the output of the second, when the first part is
nonempty or the label and the twist are `1`. -/
theorem stripELF_append : ∀ (W₁ W₂ : List α) (Q : π) (fs₁ fs₂ ds₁ ds₂ : List (Σ b : Fin R₀.letters, Fin (readers b)))
    (lam ρ : H) (h : R.Perms) (s : H) (c : Fin M.blocks), fs₁.length = W₁.length → ds₁.length = W₁.length →
    (W₁ = [] → h = 1 ∧ s = 1) →
    stripELF far dualL nextPort portW lift P gateEL idEL xC tC (W₁ ++ W₂) Q (fs₁ ++ fs₂) (ds₁ ++ ds₂) lam ρ h s c =
      stripELF far dualL nextPort portW lift P gateEL idEL
        (fun c₁ => stripELF far dualL nextPort portW lift P gateEL idEL xC tC W₂ (innerPort nextPort W₁ Q) fs₂ ds₂
          lam (nestBottom dualL nextPort lift W₁ Q ρ) 1 1 c₁)
        tC W₁ Q fs₁ ds₁ (leftLift lift (lettersAt nextPort far W₂ (innerPort nextPort W₁ Q)) lam) ρ h s c
  | [], W₂, Q, [], fs₂, [], ds₂, lam, ρ, h, s, c, _, _, hh => by
      obtain ⟨rfl, rfl⟩ := hh rfl
      rfl
  | a :: W₁, W₂, Q, f :: fs₁, fs₂, d :: ds₁, ds₂, lam, ρ, h, s, c, hf, hd, _ => by
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hf hd
      have hlet : leftLift lift (lettersAt nextPort far (W₁ ++ W₂) (nextPort a Q)) lam =
          leftLift lift (lettersAt nextPort far W₁ (nextPort a Q))
            (leftLift lift (lettersAt nextPort far W₂ (innerPort nextPort (a :: W₁) Q)) lam) := by
        rw [lettersAt_append, leftLift_append]
        rfl
      have IH : ∀ c₁, stripELF far dualL nextPort portW lift P gateEL idEL xC tC (W₁ ++ W₂) (nextPort a Q)
          (fs₁ ++ fs₂) (ds₁ ++ ds₂) lam (leftLift lift [dualL a Q] ρ) 1 1 c₁ =
            stripELF far dualL nextPort portW lift P gateEL idEL
              (fun c₂ => stripELF far dualL nextPort portW lift P gateEL idEL xC tC W₂
                (innerPort nextPort (a :: W₁) Q) fs₂ ds₂ lam (nestBottom dualL nextPort lift (a :: W₁) Q ρ) 1 1 c₂)
              tC W₁ (nextPort a Q) fs₁ ds₁ (leftLift lift (lettersAt nextPort far W₂ (innerPort nextPort (a :: W₁) Q))
                lam) (leftLift lift [dualL a Q] ρ) 1 1 c₁ :=
        fun c₁ => stripELF_append W₁ W₂ (nextPort a Q) fs₁ fs₂ ds₁ ds₂ lam _ 1 1 c₁ hf hd (fun _ => ⟨rfl, rfl⟩)
      simp only [List.cons_append, stripELF_cons]
      rw [hlet]
      simp only [IH]
  | [], _, _, _ :: _, _, _, _, _, _, _, _, _, hf, _, _ => by simp at hf
  | [], _, _, [], _, _ :: _, _, _, _, _, _, _, _, hd, _ => by simp at hd
  | _ :: _, _, _, [], _, _, _, _, _, _, _, _, hf, _, _ => by simp at hf
  | _ :: _, _, _, _ :: _, _, [], _, _, _, _, _, _, _, hd, _ => by simp at hd

end LettersF

section LettersUnit

variable (far dualL : α → π → Fin R.letters) (nextPort : α → π → π) (portW : π → List (Fin R.letters))
  (P : ProbeTables M hsize Λ val)

/-- **At the trivial lifts the letter updates read at the left lift of the child are the letter updates over the
datum.** -/
theorem stripELF_unit (gateE : α → π → R.Perms → P.LEntry)
    (idE : (Σ a : Fin R.letters, Fin (R.readerCount a)) → R.Perms → Fin M.blocks → P.Entry)
    (xC : Fin M.blocks → P.Entry) (tC : R.Perms) :
    ∀ (W : List α) (Q : π) (fs ds : List (Σ a : Fin R.letters, Fin (R.readerCount a))) (lam ρ : Unit) (h : R.Perms)
      (s : Unit) (c : Fin M.blocks),
      stripELF far dualL nextPort portW (fun _ => (1 : Unit)) P (fun a Q _ h _ => gateE a Q h)
          (fun x t _ _ c => idE x t c) xC tC W Q fs ds lam ρ h s c =
        stripE nextPort P gateE idE xC tC W Q fs ds h c
  | [], _, _, _, _, _, _, _, _ => rfl
  | a :: W, Q, f :: fs, d :: ds, lam, ρ, h, s, c => by
      rw [stripELF_cons, stripE_cons]
      exact congrArg (fun z => P.compE (gateE a Q h) (P.tensE (fun c₂ => idE f tC c₂) (P.tensE z (idE d 1 c))))
        (funext fun c₁ => stripELF_unit gateE idE xC tC W (nextPort a Q) fs ds lam _ 1 _ c₁)
  | _ :: _, _, [], _, _, _, _, _, _ => rfl
  | _ :: _, _, _ :: _, [], _, _, _, _, _ => rfl

end LettersUnit

end PortNest

/-! ## One letter at the lifts -/

section LetterL

variable {R₀ : RecordDatum L} (far dualL : α → π → Fin R₀.letters) (nextPort : α → π → π)
  (portW : π → List (Fin R₀.letters)) {H : Type} [Group H] {readers : Fin R₀.letters → ℕ}
  (lift : Fin R₀.letters → H) (P : ProbeTables M hsize Λ val)
  (gateEL : α → π → H → R.Perms → H → P.LEntry)
  (idEL : (Σ b : Fin R₀.letters, Fin (readers b)) → R.Perms → H → H → Fin M.blocks → P.Entry) (tC : R.Perms)

/-- **The stored value of one letter at the lifts** `a` at the port `Q` (Lemma 14.37: a letter has a finite table):
at the right lift `ρ`, the label `h` and the twist `s` of the level and the left lift `lam` of the
output of the child, the gate of the letter on the tensor step of the far identity, read at `lam` and the twist of the
rest of the level, with the tensor step of the child and of the dual identity. -/
def letterValL (a : α) (Q : π) (f d : Σ b : Fin R₀.letters, Fin (readers b)) (lam ρ : H) (h : R.Perms) (s : H)
    (c : Fin M.blocks) : StripVal P :=
  match idEL d 1 1 ρ c with
  | some (some (g₂, r')) =>
      (P.outLeft r',
        P.compE (gateEL a Q ρ h s) (P.tensE (fun c₂ => idEL f tC
          (lam⁻¹ * leftLift lift (portW (nextPort a Q) ++ [dualL a Q]) ρ) lam c₂)
          (P.tensE (fun _ => none) (some (some (g₂, r'))))),
        P.compE (gateEL a Q ρ h s) (P.tensE (fun c₂ => idEL f tC
          (lam⁻¹ * leftLift lift (portW (nextPort a Q) ++ [dualL a Q]) ρ) lam c₂)
          (P.tensE (fun _ => some none) (some (some (g₂, r'))))),
        fun r => P.compE (gateEL a Q ρ h s) (P.tensE (fun c₂ => idEL f tC
          (lam⁻¹ * leftLift lift (portW (nextPort a Q) ++ [dualL a Q]) ρ) lam c₂)
          (P.tensE (fun _ => some (some (1, r))) (some (some (g₂, r'))))))
  | e => (c, P.compE (gateEL a Q ρ h s) (P.tensE (fun c₂ => idEL f tC
          (lam⁻¹ * leftLift lift (portW (nextPort a Q) ++ [dualL a Q]) ρ) lam c₂) e),
      P.compE (gateEL a Q ρ h s) (P.tensE (fun c₂ => idEL f tC
          (lam⁻¹ * leftLift lift (portW (nextPort a Q) ++ [dualL a Q]) ρ) lam c₂) e),
      fun _ => P.compE (gateEL a Q ρ h s) (P.tensE (fun c₂ => idEL f tC
          (lam⁻¹ * leftLift lift (portW (nextPort a Q) ++ [dualL a Q]) ρ) lam c₂) e))

/-- The strip value at the lifts of one letter of a word subdivision is well formed. -/
theorem letterValL_ok (a : α) (Q : π) (f d : Σ b : Fin R₀.letters, Fin (readers b)) (lam ρ : H) (h : R.Perms)
    (s : H) (c : Fin M.blocks) :
    ValOK P (letterValL dualL nextPort portW lift P gateEL idEL tC a Q f d lam ρ h s c) := by
  rcases hid : idEL d 1 1 ρ c with _ | _ | ⟨g₂, r'⟩
  · simp only [letterValL, hid]
    exact ⟨P.compE_const (P.tensE_const _ (Or.inl rfl)), P.compE_const (P.tensE_const _ (Or.inl rfl))⟩
  · simp only [letterValL, hid]
    exact ⟨P.compE_const (P.tensE_const _ (Or.inr rfl)), P.compE_const (P.tensE_const _ (Or.inr rfl))⟩
  · simp only [letterValL, hid]
    exact ⟨P.compE_const (P.tensE_const _ (P.tensE_const_left (Or.inl rfl) _)),
      P.compE_const (P.tensE_const _ (P.tensE_const_left (Or.inr rfl) _))⟩

/-- **The stored value of one letter at the lifts is its letter update at the lifts**
(Lemmas 13.25, 14.24 and 14.37). -/
theorem applyVal_letterValL (a : α) (Q : π) (f d : Σ b : Fin R₀.letters, Fin (readers b)) (lam ρ : H)
    (h : R.Perms) (s : H) (c : Fin M.blocks) (xC : Fin M.blocks → P.Entry) :
    applyVal P (letterValL dualL nextPort portW lift P gateEL idEL tC a Q f d lam ρ h s c) xC =
      PortNest.stripELF far dualL nextPort portW lift P gateEL idEL xC tC [a] Q [f] [d] lam ρ h s c := by
  rw [PortNest.stripELF_cons]
  simp only [PortNest.lettersAt, leftLift_nil]
  rcases hid : idEL d 1 1 ρ c with _ | _ | ⟨g₂, r'⟩
  · simp only [letterValL, hid, applyVal]
    have hK : P.IsConst (P.compE (gateEL a Q ρ h s) (P.tensE (fun c₂ => idEL f tC
        (lam⁻¹ * leftLift lift (portW (nextPort a Q) ++ [dualL a Q]) ρ) lam c₂) none)) :=
      P.compE_const (P.tensE_const _ (Or.inl rfl))
    rcases xC c with _ | _ | ⟨g, r⟩
    · rfl
    · rfl
    · exact ProbeTables.scaleE_const hK g
  · simp only [letterValL, hid, applyVal]
    have hK : P.IsConst (P.compE (gateEL a Q ρ h s) (P.tensE (fun c₂ => idEL f tC
        (lam⁻¹ * leftLift lift (portW (nextPort a Q) ++ [dualL a Q]) ρ) lam c₂) (some none))) :=
      P.compE_const (P.tensE_const _ (Or.inr rfl))
    rcases xC c with _ | _ | ⟨g, r⟩
    · rfl
    · rfl
    · exact ProbeTables.scaleE_const hK g
  · simp only [letterValL, hid, applyVal]
    rw [P.tensE_some (fun c₁ => PortNest.stripELF far dualL nextPort portW lift P gateEL idEL xC tC [] (nextPort a Q)
      [] [] lam (leftLift lift [dualL a Q] ρ) 1 1 c₁)]
    rcases hx : xC (P.outLeft r') with _ | _ | ⟨g, r⟩
    · simp only [applyE, PortNest.stripELF, hx]
    · simp only [applyE, PortNest.stripELF, hx]
    · simp only [applyE, PortNest.stripELF, hx]
      rw [← ProbeTables.scaleE_one_unit g r, P.tensE_scaleE_left, P.tensE_scaleE_right, P.compE_scaleE]

end LetterL

section Letter

variable (P : ProbeTables M hsize Λ val)
  (gateE : α → π → R.Perms → P.LEntry)
  (idE : (Σ a : Fin R.letters, Fin (R.readerCount a)) → R.Perms → Fin M.blocks → P.Entry) (tC : R.Perms)

/-- **The stored value of one letter** `a` at the port `Q` (Lemma 14.37: a letter has a finite table): the gate of the
letter on the tensor step of the far identity with the tensor step of the child and the dual identity. -/
def letterVal (a : α) (Q : π) (f d : Σ a : Fin R.letters, Fin (R.readerCount a))
    (h : R.Perms) (c : Fin M.blocks) : StripVal P :=
  match idE d 1 c with
  | some (some (g₂, r')) =>
      (P.outLeft r',
        P.compE (gateE a Q h) (P.tensE (fun c₂ => idE f tC c₂) (P.tensE (fun _ => none) (some (some (g₂, r'))))),
        P.compE (gateE a Q h) (P.tensE (fun c₂ => idE f tC c₂) (P.tensE (fun _ => some none) (some (some (g₂, r'))))),
        fun r => P.compE (gateE a Q h)
          (P.tensE (fun c₂ => idE f tC c₂) (P.tensE (fun _ => some (some (1, r))) (some (some (g₂, r'))))))
  | e => (c, P.compE (gateE a Q h) (P.tensE (fun c₂ => idE f tC c₂) e),
      P.compE (gateE a Q h) (P.tensE (fun c₂ => idE f tC c₂) e),
      fun _ => P.compE (gateE a Q h) (P.tensE (fun c₂ => idE f tC c₂) e))

variable (nextPort : α → π → π)

end Letter

section Append

variable (nextPort : α → π → π) (P : ProbeTables M hsize Λ val)
  (gateE : α → π → R.Perms → P.LEntry)
  (idE : (Σ a : Fin R.letters, Fin (R.readerCount a)) → R.Perms → Fin M.blocks → P.Entry) (tC : R.Perms)

/-- The inner port after the letters of `W₁ ++ W₂` is the inner port after `W₂` from the inner port after `W₁`. -/
theorem innerPort_append : ∀ (W₁ W₂ : List α) (Q : π),
    innerPort nextPort (W₁ ++ W₂) Q = innerPort nextPort W₂ (innerPort nextPort W₁ Q)
  | [], _, _ => rfl
  | a :: W₁, W₂, Q => innerPort_append W₁ W₂ (nextPort a Q)

/-- **The letter updates of a concatenation** (Lemma 14.37: a concatenation passes the intermediate block and
direction and multiplies the increments): those of the first part around those of the second, the second at the inner
port of the first part and the twist `1`, when the first part is nonempty or the twist is `1`; the statement at the
trivial lifts of `PortNest.stripELF_append`. -/
theorem stripE_append (xC : Fin M.blocks → P.Entry) :
    ∀ (W₁ W₂ : List α) (Q : π) (fs₁ fs₂ ds₁ ds₂ : List (Σ a : Fin R.letters, Fin (R.readerCount a)))
      (h : R.Perms) (c : Fin M.blocks), fs₁.length = W₁.length → ds₁.length = W₁.length → (W₁ = [] → h = 1) →
      stripE nextPort P gateE idE xC tC (W₁ ++ W₂) Q (fs₁ ++ fs₂) (ds₁ ++ ds₂) h c =
        stripE nextPort P gateE idE
          (fun c₁ => stripE nextPort P gateE idE xC tC W₂ (innerPort nextPort W₁ Q) fs₂ ds₂ 1 c₁)
          tC W₁ Q fs₁ ds₁ h c
  | [], W₂, Q, [], fs₂, [], ds₂, h, c, _, _, hh => by
      rw [hh rfl]
      rfl
  | a :: W₁, W₂, Q, x :: fs₁, fs₂, ds₁, ds₂, h, c, hf, hd, hh => by
      have key := PortNest.stripELF_append (fun _ _ => x.1) (fun _ _ => x.1) nextPort (fun _ => [])
        (fun _ => (1 : Unit)) P (fun a Q _ h _ => gateE a Q h) (fun x t _ _ c => idE x t c) xC tC (a :: W₁) W₂ Q
        (x :: fs₁) fs₂ ds₁ ds₂ () () h () c hf hd (fun h0 => absurd h0 (List.cons_ne_nil _ _))
      rw [PortNest.stripELF_unit, PortNest.stripELF_unit] at key
      rw [key]
      exact congrArg (fun z => stripE nextPort P gateE idE z tC (a :: W₁) Q (x :: fs₁) ds₁ h c)
        (funext fun c₁ => PortNest.stripELF_unit _ _ nextPort _ P gateE idE xC tC W₂ _ fs₂ ds₂ () _ 1 _ c₁)
  | [], _, _, _ :: _, _, _, _, _, _, hf, _, _ => by simp at hf
  | [], _, _, [], _, _ :: _, _, _, _, _, hd, _ => by simp at hd
  | _ :: _, _, _, [], _, _, _, _, _, hf, _, _ => by simp at hf

end Append

section Words

variable (PD : DecoProgram) (nextPort : α → π → π) (wl : Letter → α)

/-- **The travelling word of a subdivision along a node** of the decorated program, read in the orientation `b`. -/
def stripWord (j : ℕ) (b : Bool) : List α := (decoWordAt PD j b).map fun t => wl t.1

/-- **The inner port after the letters of a node**, by node: a concatenation passes the port through its first part,
then its second. -/
def portMemo (j : ℕ) (b : Bool) (Q : π) : π :=
  match PD.node j with
  | .cat l r =>
      if _hl : l < j then
        if _hr : r < j then
          (if b then portMemo r b (portMemo l b Q) else portMemo l b (portMemo r b Q))
        else portMemo l b Q
      else if _hr : r < j then portMemo r b Q else Q
  | .dual i => if _hi : i < j then portMemo i (!b) Q else Q
  | .deco _ i => if _hi : i < j then portMemo i b Q else Q
  | _ => innerPort nextPort (stripWord PD wl j b) Q
termination_by j

variable {PD wl}

/-- The decorated word of a concatenation in an orientation: the first part, then the second. -/
theorem decoWordAt_cat_or {j l r : ℕ} (hn : PD.node j = .cat l r) (hl : l < j) (hr : r < j) (b : Bool) :
    decoWordAt PD j b = decoWordAt PD (if b then l else r) b ++ decoWordAt PD (if b then r else l) b := by
  rw [decoWordAt_cat hn hl hr]
  cases b <;> rfl

/-- The strip word of a concatenation node with earlier arguments is the strip words of its arguments, in the order
given by the side. -/
theorem stripWord_cat {j l r : ℕ} (hn : PD.node j = .cat l r) (hl : l < j) (hr : r < j) (b : Bool) :
    stripWord PD wl j b = stripWord PD wl (if b then l else r) b ++ stripWord PD wl (if b then r else l) b := by
  unfold stripWord
  rw [decoWordAt_cat_or hn hl hr, List.map_append]

/-- The strip word of a node has the length of the node. -/
theorem length_stripWord (j : ℕ) (b : Bool) : (stripWord PD wl j b).length = PD.len j := by
  simp [stripWord]

/-- The strip word of a decoration node is the strip word of its argument. -/
theorem stripWord_deco {j hd i : ℕ} (hn : PD.node j = .deco hd i) (hi : i < j) (b : Bool) :
    stripWord PD wl j b = stripWord PD wl i b := by
  unfold stripWord
  rw [decoWordAt_of_read hn]
  cases b <;> simp [DecoNode.read, hi, decoWordAt, List.map_reverse, List.map_map, Function.comp_def,
    DecoLetter.dual, DecoLetter.decorate]

variable (PD wl)

/-- **The port memo is the inner port of the travelling word of the node.** -/
theorem portMemo_spec : ∀ (j : ℕ) (b : Bool) (Q : π),
    portMemo PD nextPort wl j b Q = innerPort nextPort (stripWord PD wl j b) Q := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro b Q
  rw [portMemo]
  split
  · rename_i l r hn
    by_cases hl : l < j
    · by_cases hr : r < j
      · simp only [hl, hr, ↓reduceDIte]
        rw [stripWord_cat hn hl hr]
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [ih r hr, ih l hl, innerPort_append]
        · simp only [↓reduceIte]
          rw [ih l hl, ih r hr, innerPort_append]
      · simp only [hl, hr, ↓reduceDIte]
        rw [ih l hl]
        unfold stripWord
        rw [decoWordAt_cat_left hn hl hr]
    · by_cases hr : r < j
      · simp only [hl, hr, ↓reduceDIte]
        rw [ih r hr]
        unfold stripWord
        rw [decoWordAt_cat_right hn hl hr]
      · simp only [hl, hr, ↓reduceDIte]
        unfold stripWord
        rw [decoWordAt_cat_none hn hl hr]
        rfl
  · rename_i i hn
    by_cases hi : i < j
    · simp only [hi, ↓reduceDIte]
      rw [ih i hi]
      unfold stripWord
      rw [decoWordAt_dual hn hi]
    · simp only [hi, ↓reduceDIte]
      unfold stripWord
      rw [decoWordAt_dual_none hn hi]
      rfl
  · rename_i hd i hn
    by_cases hi : i < j
    · simp only [hi, ↓reduceDIte]
      rw [ih i hi, stripWord_deco hn hi]
    · simp only [hi, ↓reduceDIte]
      unfold stripWord
      rw [decoWordAt_deco_none hn hi]
      rfl
  · rfl

end Words

section Sel

variable (PD : DecoProgram) (D : DecoReading R) {β : Type}
  (sF sD : (Σ a : Fin R.letters, Fin (R.readerCount a)) → β)

/-- **The far selections along a node**: the selected letters of the node under the accumulated member `g`, through
`sF`. -/
def stripFar (j : ℕ) (b : Bool) (g : R.Perms) : List β := (decoWordAt PD j b).map fun t => sF (D.selOf g t)

/-- **The dual selections along a node**: the selected dual letters of the node under the accumulated member `g'`,
through `sD`. -/
def stripDual (j : ℕ) (b : Bool) (g' : R.Perms) : List β :=
  (decoWordAt PD j b).map fun t => sD (D.selOf g' (DecoLetter.dual t))

variable {PD D sF sD}

/-- The far selected word of a concatenation node is the far words of its arguments, in the order given by the side.
-/
theorem stripFar_cat {j l r : ℕ} (hn : PD.node j = .cat l r) (hl : l < j) (hr : r < j) (b : Bool) (g : R.Perms) :
    stripFar PD D sF j b g =
      stripFar PD D sF (if b then l else r) b g ++ stripFar PD D sF (if b then r else l) b g := by
  unfold stripFar
  rw [decoWordAt_cat_or hn hl hr, List.map_append]

/-- The dual selected word of a concatenation node is the dual words of its arguments, in the order given by the side.
-/
theorem stripDual_cat {j l r : ℕ} (hn : PD.node j = .cat l r) (hl : l < j) (hr : r < j) (b : Bool) (g' : R.Perms) :
    stripDual PD D sD j b g' =
      stripDual PD D sD (if b then l else r) b g' ++ stripDual PD D sD (if b then r else l) b g' := by
  unfold stripDual
  rw [decoWordAt_cat_or hn hl hr, List.map_append]

/-- The far selected word of a node has the length of the node. -/
theorem length_stripFar (j : ℕ) (b : Bool) (g : R.Perms) : (stripFar PD D sF j b g).length = PD.len j := by
  simp [stripFar]

/-- The dual selected word of a node has the length of the node. -/
theorem length_stripDual (j : ℕ) (b : Bool) (g' : R.Perms) : (stripDual PD D sD j b g').length = PD.len j := by
  simp [stripDual]

/-- The far selected word of a decoration node is that of its argument at the label multiplied by the decoration
value. -/
theorem stripFar_deco {j hd i : ℕ} (hn : PD.node j = .deco hd i) (hi : i < j) (b : Bool) (g : R.Perms) :
    stripFar PD D sF j b g = stripFar PD D sF i b (g * D.decoVal hd) := by
  unfold stripFar
  rw [decoWordAt_of_read hn]
  cases b <;> simp [DecoNode.read, hi, decoWordAt, List.map_reverse, List.map_map, Function.comp_def,
    DecoReading.selOf_decorate, DecoReading.selOf_dual_decorate]

/-- The dual selected word of a decoration node is that of its argument at the label multiplied by the decoration
value. -/
theorem stripDual_deco {j hd i : ℕ} (hn : PD.node j = .deco hd i) (hi : i < j) (b : Bool) (g' : R.Perms) :
    stripDual PD D sD j b g' = stripDual PD D sD i b (g' * D.decoVal hd) := by
  unfold stripDual
  rw [decoWordAt_of_read hn]
  cases b <;> simp [DecoNode.read, hi, decoWordAt, List.map_reverse, List.map_map, Function.comp_def,
    DecoReading.selOf_decorate, DecoReading.selOf_dual_decorate, decoLetter_dual_dual]

end Sel

section Memo

variable (P : ProbeTables M hsize Λ val) (PD : DecoProgram) (D : DecoReading R)
  (nextPort : α → π → π) (wl : Letter → α)
  (sF sD : (Σ a : Fin R.letters, Fin (R.readerCount a)) → (Σ a : Fin R.letters, Fin (R.readerCount a)))
  (gateE : α → π → R.Perms → P.LEntry)
  (idE : (Σ a : Fin R.letters, Fin (R.readerCount a)) → R.Perms → Fin M.blocks → P.Entry) (tC : R.Perms)

/-- **The stored value of a word subdivision along a node** (Lemma 14.37: for every node of the decorated word the
effect on a normalised incoming direction is stored, memoised by node, true block, finite data at its ends, orientation
and accumulated member of `G`): by node, orientation, accumulated members of the far and dual selections, port, twist
and column; a concatenation composes the values of its parts, the second at the twist `1`, the inner port of the first
part and the column of the child of the first part. -/
def stripMemo (j : ℕ) (b : Bool) (g g' : R.Perms) (Q : π) (h : R.Perms) (c : Fin M.blocks) :
    StripVal P :=
  match PD.node j with
  | .cat l r =>
      if _hl : l < j then
        if _hr : r < j then
          (if b then
            (if PD.len l = 0 then stripMemo r b g g' Q h c
            else compVal P (stripMemo l b g g' Q h c)
              (stripMemo r b g g' (portMemo PD nextPort wl l b Q) 1 (stripMemo l b g g' Q h c).1))
          else
            (if PD.len r = 0 then stripMemo l b g g' Q h c
            else compVal P (stripMemo r b g g' Q h c)
              (stripMemo l b g g' (portMemo PD nextPort wl r b Q) 1 (stripMemo r b g g' Q h c).1)))
        else stripMemo l b g g' Q h c
      else if _hr : r < j then stripMemo r b g g' Q h c else idVal P c
  | .dual i => if _hi : i < j then stripMemo i (!b) g g' Q h c else idVal P c
  | .deco hd i => if _hi : i < j then stripMemo i b (g * D.decoVal hd) (g' * D.decoVal hd) Q h c else idVal P c
  | _ =>
      match decoWordAt PD j b with
      | [t] => letterVal P gateE idE tC (wl t.1) Q (sF (D.selOf g t)) (sD (D.selOf g' (DecoLetter.dual t))) h c
      | _ => idVal P c
termination_by j

end Memo

/-! ## The stored values at the lifts -/

section LiftsMemo

variable (PD : DecoProgram) (nextPort : α → π → π) (wl : Letter → α) {R₀ : RecordDatum L}
  (far dualL : α → π → Fin R₀.letters) {H : Type} [Group H] (lift : Fin R₀.letters → H)

/-- **One letter on the port with the permutations of the far word and of the reversed dual word** (Lemma 14.37:
the permutation of a word is stored, multiplied in traversal order). -/
def stripLiftStep (a : α) (x : π × H × H) : π × H × H :=
  (nextPort a x.1, lift (far a x.1) * x.2.1, x.2.2 * lift (dualL a x.1))

/-- **The port after the letters of a node, with the permutations of its far word and of its reversed dual word**,
by node (`portMemo` on the ports with the two permutations). -/
def stripLiftsMemo (j : ℕ) (b : Bool) (Q : π) : π × H × H :=
  portMemo PD (stripLiftStep nextPort far dualL lift) wl j b (Q, 1, 1)

/-- The inner port of the lifted step after the letters of `W` is the inner port after `W` with the lifts of the far
letters multiplied on the left and of the reversed dual letters on the right. -/
theorem innerPort_stripLiftStep : ∀ (W : List α) (Q : π) (p q : H),
    innerPort (stripLiftStep nextPort far dualL lift) W (Q, p, q) =
      (innerPort nextPort W Q, wordPerm lift (PortNest.lettersAt nextPort far W Q) * p,
        q * wordPerm lift (PortNest.lettersAt nextPort dualL W Q).reverse)
  | [], Q, p, q => by simp [innerPort, PortNest.lettersAt]
  | a :: W, Q, p, q => by
      change innerPort (stripLiftStep nextPort far dualL lift) W
          (nextPort a Q, lift (far a Q) * p, q * lift (dualL a Q)) = _
      rw [innerPort_stripLiftStep W (nextPort a Q)]
      simp only [innerPort, PortNest.lettersAt, wordPerm_cons, List.reverse_cons, wordPerm_append, wordPerm_nil,
        one_mul, mul_assoc]

/-- **The lifts memo is the inner port of the travelling word with the permutations of its far word and of its
reversed dual word.** -/
theorem stripLiftsMemo_spec (j : ℕ) (b : Bool) (Q : π) :
    stripLiftsMemo PD nextPort wl far dualL lift j b Q =
      (innerPort nextPort (stripWord PD wl j b) Q,
        wordPerm lift (PortNest.lettersAt nextPort far (stripWord PD wl j b) Q),
        wordPerm lift (PortNest.lettersAt nextPort dualL (stripWord PD wl j b) Q).reverse) := by
  rw [stripLiftsMemo, portMemo_spec, innerPort_stripLiftStep, mul_one, one_mul]

/-- The far lift of the outer part of a concatenation: the left lift moved past the far letters of the inner part. -/
theorem permLift_stripLiftsMemo_far (j : ℕ) (b : Bool) (Q : π) (lam : H) :
    permLift (stripLiftsMemo PD nextPort wl far dualL lift j b Q).2.1 lam =
      leftLift lift (PortNest.lettersAt nextPort far (stripWord PD wl j b) Q) lam := by
  rw [stripLiftsMemo_spec]
  rfl

/-- The right lift of the inner part of a concatenation: the right lift moved past the dual letters of the outer
part. -/
theorem permLift_stripLiftsMemo_dual (j : ℕ) (b : Bool) (Q : π) (ρ : H) :
    permLift (stripLiftsMemo PD nextPort wl far dualL lift j b Q).2.2 ρ =
      PortNest.nestBottom dualL nextPort lift (stripWord PD wl j b) Q ρ := by
  rw [stripLiftsMemo_spec, PortNest.nestBottom_eq]
  rfl

end LiftsMemo

section MemoL

variable (P : ProbeTables M hsize Λ val) (PD : DecoProgram) (D : DecoReading R)
  (nextPort : α → π → π) (wl : Letter → α) {R₀ : RecordDatum L} (far dualL : α → π → Fin R₀.letters)
  (portW : π → List (Fin R₀.letters)) {H : Type} [Group H] {readers : Fin R₀.letters → ℕ}
  (lift : Fin R₀.letters → H)
  (sF sD : (Σ a : Fin R.letters, Fin (R.readerCount a)) → (Σ b : Fin R₀.letters, Fin (readers b)))
  (gateEL : α → π → H → R.Perms → H → P.LEntry)
  (idEL : (Σ b : Fin R₀.letters, Fin (readers b)) → R.Perms → H → H → Fin M.blocks → P.Entry) (tC : R.Perms)

/-- **The stored value of a word subdivision along a node at the lifts** (Lemma 14.37: the block map, cup or strip
update is cached by decorated address, orientation, right lift, endpoint data and accumulated slot
permutation): by node, orientation, accumulated members of the far and dual selections, port, left lift `lam` of the
output of the child, right lift, label, twist and column. A concatenation composes the values of its parts: the outer
part at the left lift of the inner part's output (`lam` moved past the far letters of the inner part), the inner part
at the right lift moved past the dual letters of the outer part, at the inner port of the outer part, at the label and
the twist `1` and the column of the child of the outer part. -/
def stripMemoL (j : ℕ) (b : Bool) (g g' : R.Perms) (Q : π) (lam ρ : H) (h : R.Perms) (s : H) (c : Fin M.blocks) :
    StripVal P :=
  match PD.node j with
  | .cat l r =>
      if _hl : l < j then
        if _hr : r < j then
          (if b then
            (if PD.len l = 0 then stripMemoL r b g g' Q lam ρ h s c
            else compVal P
              (stripMemoL l b g g' Q
                (permLift (stripLiftsMemo PD nextPort wl far dualL lift r b (portMemo PD nextPort wl l b Q)).2.1 lam)
                ρ h s c)
              (stripMemoL r b g g' (portMemo PD nextPort wl l b Q) lam
                (permLift (stripLiftsMemo PD nextPort wl far dualL lift l b Q).2.2 ρ) 1 1
                (stripMemoL l b g g' Q
                  (permLift (stripLiftsMemo PD nextPort wl far dualL lift r b (portMemo PD nextPort wl l b Q)).2.1 lam)
                  ρ h s c).1))
          else
            (if PD.len r = 0 then stripMemoL l b g g' Q lam ρ h s c
            else compVal P
              (stripMemoL r b g g' Q
                (permLift (stripLiftsMemo PD nextPort wl far dualL lift l b (portMemo PD nextPort wl r b Q)).2.1 lam)
                ρ h s c)
              (stripMemoL l b g g' (portMemo PD nextPort wl r b Q) lam
                (permLift (stripLiftsMemo PD nextPort wl far dualL lift r b Q).2.2 ρ) 1 1
                (stripMemoL r b g g' Q
                  (permLift (stripLiftsMemo PD nextPort wl far dualL lift l b (portMemo PD nextPort wl r b Q)).2.1 lam)
                  ρ h s c).1)))
        else stripMemoL l b g g' Q lam ρ h s c
      else if _hr : r < j then stripMemoL r b g g' Q lam ρ h s c else idVal P c
  | .dual i => if _hi : i < j then stripMemoL i (!b) g g' Q lam ρ h s c else idVal P c
  | .deco hd i =>
      if _hi : i < j then stripMemoL i b (g * D.decoVal hd) (g' * D.decoVal hd) Q lam ρ h s c else idVal P c
  | _ =>
      match decoWordAt PD j b with
      | [t] => letterValL dualL nextPort portW lift P gateEL idEL tC (wl t.1) Q (sF (D.selOf g t))
          (sD (D.selOf g' (DecoLetter.dual t))) lam ρ h s c
      | _ => idVal P c
termination_by j

/-- The stored values at the lifts along the nodes are undefined or zero at the undefined and the zero entry. -/
theorem stripMemoL_ok : ∀ (j : ℕ) (b : Bool) (g g' : R.Perms) (Q : π) (lam ρ : H) (h : R.Perms) (s : H)
    (c : Fin M.blocks),
    ValOK P (stripMemoL P PD D nextPort wl far dualL portW lift sF sD gateEL idEL tC j b g g' Q lam ρ h s c) := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro b g g' Q lam ρ h s c
  rw [stripMemoL]
  rcases hn : PD.node j with _ | p | ⟨l, r⟩ | i | ⟨hd, i⟩
  · dsimp only
    split
    · exact letterValL_ok dualL nextPort portW lift P gateEL idEL tC _ _ _ _ _ _ _ _ _
    · exact idVal_ok c
  · dsimp only
    split
    · exact letterValL_ok dualL nextPort portW lift P gateEL idEL tC _ _ _ _ _ _ _ _ _
    · exact idVal_ok c
  · dsimp only
    by_cases hl : l < j
    · by_cases hr : r < j
      · simp only [hl, hr, ↓reduceDIte]
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte]
          split
          · exact ih l hl _ _ _ _ _ _ _ _ _
          · exact compVal_ok (ih r hr _ _ _ _ _ _ _ _ _) (ih l hl _ _ _ _ _ _ _ _ _)
        · simp only [↓reduceIte]
          split
          · exact ih r hr _ _ _ _ _ _ _ _ _
          · exact compVal_ok (ih l hl _ _ _ _ _ _ _ _ _) (ih r hr _ _ _ _ _ _ _ _ _)
      · simp only [hl, hr, ↓reduceDIte]
        exact ih l hl _ _ _ _ _ _ _ _ _
    · by_cases hr : r < j
      · simp only [hl, hr, ↓reduceDIte]
        exact ih r hr _ _ _ _ _ _ _ _ _
      · simp only [hl, hr, ↓reduceDIte]
        exact idVal_ok c
  · dsimp only
    by_cases hi : i < j
    · simp only [hi, ↓reduceDIte]
      exact ih i hi _ _ _ _ _ _ _ _ _
    · simp only [hi, ↓reduceDIte]
      exact idVal_ok c
  · dsimp only
    by_cases hi : i < j
    · simp only [hi, ↓reduceDIte]
      exact ih i hi _ _ _ _ _ _ _ _ _
    · simp only [hi, ↓reduceDIte]
      exact idVal_ok c

/-- **The stored value at the lifts along a node gives the letter updates at the lifts of the subdivision on the word
of the node** (Lemmas 13.25, 14.24 and 14.37): at every left lift of the output of the child and every child
entries, the value of `stripMemoL` is `PortNest.stripELF` on the travelling word, the far selections and the dual
selections of the node. -/
theorem applyVal_stripMemoL : ∀ (j : ℕ) (b : Bool) (g g' : R.Perms) (Q : π) (lam ρ : H) (h : R.Perms) (s : H)
    (c : Fin M.blocks) (xC : Fin M.blocks → P.Entry),
    applyVal P (stripMemoL P PD D nextPort wl far dualL portW lift sF sD gateEL idEL tC j b g g' Q lam ρ h s c) xC =
      PortNest.stripELF far dualL nextPort portW lift P gateEL idEL xC tC (stripWord PD wl j b) Q
        (stripFar PD D sF j b g) (stripDual PD D sD j b g') lam ρ h s c := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro b g g' Q lam ρ h s c xC
  have hnil : ∀ (hw : decoWordAt PD j b = []),
      PortNest.stripELF far dualL nextPort portW lift P gateEL idEL xC tC (stripWord PD wl j b) Q
        (stripFar PD D sF j b g) (stripDual PD D sD j b g') lam ρ h s c = xC c := by
    intro hw
    simp only [stripWord, stripFar, stripDual, hw, List.map_nil]
    rfl
  rw [stripMemoL]
  rcases hn : PD.node j with _ | p | ⟨l, r⟩ | i | ⟨hd, i⟩
  · dsimp only
    rw [decoWordAt_empty hn b, hnil (decoWordAt_empty hn b)]
    exact applyVal_idVal c xC
  · dsimp only
    obtain ⟨t, ht⟩ : ∃ t, decoWordAt PD j b = [t] := by
      rw [decoWordAt_of_read hn]
      cases b <;> simp [DecoNode.read]
    rw [ht, applyVal_letterValL far]
    simp only [stripWord, stripFar, stripDual, ht, List.map_cons, List.map_nil]
  · dsimp only
    by_cases hl : l < j
    · by_cases hr : r < j
      · simp only [hl, hr, ↓reduceDIte]
        rw [stripWord_cat hn hl hr, stripFar_cat hn hl hr, stripDual_cat hn hl hr]
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte]
          split
          · rename_i h0
            have hW : stripWord PD wl r false = [] :=
              List.eq_nil_of_length_eq_zero ((length_stripWord r false).trans h0)
            have hF : stripFar PD D sF r false g = [] :=
              List.eq_nil_of_length_eq_zero ((length_stripFar r false g).trans h0)
            have hD : stripDual PD D sD r false g' = [] :=
              List.eq_nil_of_length_eq_zero ((length_stripDual r false g').trans h0)
            rw [hW, hF, hD, List.nil_append, List.nil_append, List.nil_append]
            exact ih l hl _ _ _ _ _ _ _ _ _ _
          · rename_i h0
            rw [permLift_stripLiftsMemo_far, permLift_stripLiftsMemo_dual, portMemo_spec PD nextPort wl,
              applyVal_compVal (stripMemoL_ok P PD D nextPort wl far dualL portW lift sF sD gateEL idEL tC r _ _ _ _ _ _
                _ _ _),
              PortNest.stripELF_append far dualL nextPort portW lift P gateEL idEL xC tC _ _ _ _ _ _ _ lam ρ h s c
                ((length_stripFar r false g).trans (length_stripWord r false).symm)
                ((length_stripDual r false g').trans (length_stripWord r false).symm)
                (fun hW => absurd ((length_stripWord (wl := wl) r false).symm.trans (by rw [hW]; rfl)) h0),
              ← ih r hr false g g' Q _ ρ h s c, ih l hl]
            rfl
        · simp only [↓reduceIte]
          split
          · rename_i h0
            have hW : stripWord PD wl l true = [] := List.eq_nil_of_length_eq_zero ((length_stripWord l true).trans h0)
            have hF : stripFar PD D sF l true g = [] :=
              List.eq_nil_of_length_eq_zero ((length_stripFar l true g).trans h0)
            have hD : stripDual PD D sD l true g' = [] :=
              List.eq_nil_of_length_eq_zero ((length_stripDual l true g').trans h0)
            rw [hW, hF, hD, List.nil_append, List.nil_append, List.nil_append]
            exact ih r hr _ _ _ _ _ _ _ _ _ _
          · rename_i h0
            rw [permLift_stripLiftsMemo_far, permLift_stripLiftsMemo_dual, portMemo_spec PD nextPort wl,
              applyVal_compVal (stripMemoL_ok P PD D nextPort wl far dualL portW lift sF sD gateEL idEL tC l _ _ _ _ _ _
                _ _ _),
              PortNest.stripELF_append far dualL nextPort portW lift P gateEL idEL xC tC _ _ _ _ _ _ _ lam ρ h s c
                ((length_stripFar l true g).trans (length_stripWord l true).symm)
                ((length_stripDual l true g').trans (length_stripWord l true).symm)
                (fun hW => absurd ((length_stripWord (wl := wl) l true).symm.trans (by rw [hW]; rfl)) h0),
              ← ih l hl true g g' Q _ ρ h s c, ih r hr]
            rfl
      · simp only [hl, hr, ↓reduceDIte]
        rw [ih l hl]
        simp only [stripWord, stripFar, stripDual, decoWordAt_cat_left hn hl hr]
    · by_cases hr : r < j
      · simp only [hl, hr, ↓reduceDIte]
        rw [ih r hr]
        simp only [stripWord, stripFar, stripDual, decoWordAt_cat_right hn hl hr]
      · simp only [hl, hr, ↓reduceDIte]
        rw [hnil (decoWordAt_cat_none hn hl hr b)]
        exact applyVal_idVal c xC
  · dsimp only
    by_cases hi : i < j
    · simp only [hi, ↓reduceDIte]
      rw [ih i hi]
      simp only [stripWord, stripFar, stripDual, decoWordAt_dual hn hi]
    · simp only [hi, ↓reduceDIte]
      rw [hnil (decoWordAt_dual_none hn hi b)]
      exact applyVal_idVal c xC
  · dsimp only
    by_cases hi : i < j
    · simp only [hi, ↓reduceDIte]
      rw [ih i hi, stripWord_deco hn hi, stripFar_deco hn hi, stripDual_deco hn hi]
    · simp only [hi, ↓reduceDIte]
      rw [hnil (decoWordAt_deco_none hn hi b)]
      exact applyVal_idVal c xC

end MemoL

section MemoUnit

variable (P : ProbeTables M hsize Λ val) (PD : DecoProgram) (D : DecoReading R)
  (nextPort : α → π → π) (wl : Letter → α)
  (sF sD : (Σ a : Fin R.letters, Fin (R.readerCount a)) → (Σ a : Fin R.letters, Fin (R.readerCount a)))
  (gateE : α → π → R.Perms → P.LEntry)
  (idE : (Σ a : Fin R.letters, Fin (R.readerCount a)) → R.Perms → Fin M.blocks → P.Entry) (tC : R.Perms)

/-- **At the trivial lifts the stored value at the lifts is the stored value**, for any far and dual letters and ports
of the gates. -/
theorem stripMemo_eq_unit (far dualL : α → π → Fin R.letters) (portW : π → List (Fin R.letters)) :
    ∀ (j : ℕ) (b : Bool) (g g' : R.Perms) (Q : π) (h : R.Perms) (c : Fin M.blocks),
    stripMemo P PD D nextPort wl sF sD gateE idE tC j b g g' Q h c =
      stripMemoL P PD D nextPort wl far dualL portW (fun _ => (1 : Unit)) sF sD (fun a Q _ h _ => gateE a Q h)
        (fun x t _ _ c => idE x t c) tC j b g g' Q () () h () c := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro b g g' Q h c
  rw [stripMemo, stripMemoL]
  rcases hn : PD.node j with _ | p | ⟨l, r⟩ | i | ⟨hd, i⟩
  · rfl
  · rfl
  · dsimp only
    by_cases hl : l < j
    · by_cases hr : r < j
      · simp only [hl, hr, ↓reduceDIte]
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte]
          split
          · exact ih l hl _ _ _ _ _ _
          · rw [ih r hr, ih l hl]
        · simp only [↓reduceIte]
          split
          · exact ih r hr _ _ _ _ _ _
          · rw [ih l hl, ih r hr]
      · simp only [hl, hr, ↓reduceDIte]
        exact ih l hl _ _ _ _ _ _
    · by_cases hr : r < j
      · simp only [hl, hr, ↓reduceDIte]
        exact ih r hr _ _ _ _ _ _
      · simp only [hl, hr, ↓reduceDIte]
  · dsimp only
    by_cases hi : i < j
    · simp only [hi, ↓reduceDIte]
      exact ih i hi _ _ _ _ _ _
    · simp only [hi, ↓reduceDIte]
  · dsimp only
    by_cases hi : i < j
    · simp only [hi, ↓reduceDIte]
      exact ih i hi _ _ _ _ _ _
    · simp only [hi, ↓reduceDIte]

/-- The stored values along the nodes are undefined or zero at the undefined and the zero entry: the statement at the
trivial lifts of `stripMemoL_ok`. -/
theorem stripMemo_ok : ∀ (j : ℕ) (b : Bool) (g g' : R.Perms) (Q : π) (h : R.Perms)
    (c : Fin M.blocks), ValOK P (stripMemo P PD D nextPort wl sF sD gateE idE tC j b g g' Q h c) := by
  intro j b g g' Q h c
  rw [stripMemo_eq_unit P PD D nextPort wl sF sD gateE idE tC (fun _ _ => D.lo default) (fun _ _ => D.lo default)
    (fun _ => [])]
  exact stripMemoL_ok P PD D nextPort wl _ _ _ _ sF sD _ _ tC j b g g' Q () () h () c

/-- **The stored value along a node gives the letter updates of the subdivision on the word of the node**
(Lemma 14.37): at every child entries, the value of `stripMemo` is `stripE` on the travelling word, the far selections
and the dual selections of the node; the statement at the trivial lifts of `applyVal_stripMemoL`. -/
theorem applyVal_stripMemo : ∀ (j : ℕ) (b : Bool) (g g' : R.Perms) (Q : π) (h : R.Perms)
    (c : Fin M.blocks) (xC : Fin M.blocks → P.Entry),
    applyVal P (stripMemo P PD D nextPort wl sF sD gateE idE tC j b g g' Q h c) xC =
      stripE nextPort P gateE idE xC tC (stripWord PD wl j b) Q (stripFar PD D sF j b g) (stripDual PD D sD j b g') h
        c := by
  intro j b g g' Q h c xC
  rw [stripMemo_eq_unit P PD D nextPort wl sF sD gateE idE tC (fun _ _ => D.lo default) (fun _ _ => D.lo default)
    (fun _ => []), applyVal_stripMemoL]
  exact PortNest.stripELF_unit _ _ nextPort _ P gateE idE xC tC _ Q _ _ () () h () c

end MemoUnit

section PortSelMemo

variable (PD : DecoProgram) (nextPortSel : Fin R.letters → SelWord R → SelWord R) (wl : Letter → Fin R.letters)

end PortSelMemo

section Handle

open SymPlGH.Record.Direct (CExpr CompressedExpansion portWordAt)

/-- **The strip handle is the stored value of its node at the entries of the child** (Lemma 14.37): at a strip coupon
whose travelling word is the word of the node `(j, b)`, a nonempty word, and whose oracle value carries the far
selections, moved by the top label of the child, and then the dual selections of the node under the accumulated members
`g`, `g'`, the latter read from the end; the stored value is taken at the top label of the child. -/
theorem stripSH_eq_memo {d : ℕ} (code : R.Perms ↪ Fin d) (ws : SymPlGH.Record.Direct.WordProgram)
    (X : CompressedExpansion R.signature) (A : SelAlg R) (P : ProbeTables M hsize Λ val) (O : ℕ → A.Sel)
    (nextPort : Fin R.letters → List (Fin R.letters) → List (Fin R.letters))
    (stripOf : ℕ → SymPlGH.Record.Direct.Word → SymPlGH.Record.Direct.Word → Option (List (Fin R.letters)))
    (gateE : Fin R.letters → List (Fin R.letters) → R.Perms → P.LEntry)
    (idE : (Σ a : Fin R.letters, Fin (R.readerCount a)) → R.Perms → Fin M.blocks → P.Entry)
    (idLE : List (Fin R.letters) → R.Perms → P.LEntry)
    (PD : DecoProgram) (D : DecoReading R) (wl : Letter → Fin R.letters)
    (sF sD : (Σ a : Fin R.letters, Fin (R.readerCount a)) → (Σ a : Fin R.letters, Fin (R.readerCount a)))
    (l : ℕ) (s t : ℕ × Bool) (i₁ C i₂ : CExpr R.signature) (y : List (Fin d)) (off : ℕ) (h : R.Perms) (sv : A.Sel)
    (c : Fin M.blocks) (xC : Fin M.blocks → P.Entry) (j : ℕ) (b : Bool) (g g' : R.Perms) (hj : PD.len j ≠ 0)
    (hW : stripOf l (portWordAt ws s) (portWordAt ws t) = some (stripWord PD wl j b))
    (hF : SelWord.move (topC code C (((y.drop (nVars (S := R.signature) (.table l s t))).drop (nVars i₁)).take
      (nVars C))) ((A.den (O off)).take (PD.len j)) = stripFar PD D sF j b g)
    (hD : ((A.den (O off)).drop (PD.len j)).reverse = stripDual PD D sD j b g') :
    stripSH code ws X A P O nextPort stripOf gateE idE idLE (.table l s t) i₁ C i₂ y off h sv c xC =
      applyVal P (stripMemo P PD D nextPort wl sF sD gateE idE
        (topC code C (((y.drop (nVars (S := R.signature) (.table l s t))).drop (nVars i₁)).take (nVars C)))
        j b g g' ((portWordAt ws s).map X.letterOf) h c) xC := by
  have hne : stripWord PD wl j b ≠ [] := fun h0 =>
    hj (by rw [← length_stripWord (PD := PD) (wl := wl) j b, h0, List.length_nil])
  unfold stripSH
  try dsimp only
  rw [hW]
  dsimp only
  rw [ite_eq_right hne, length_stripWord, hF, hD, applyVal_stripMemo]

/-- With the selected letters themselves, the dual selections read from the end are the selections of the genuine
dual of the node. -/
theorem stripDual_id_reverse (PD : DecoProgram) (D : DecoReading R) (j : ℕ) (b : Bool) (g' : R.Perms) :
    (stripDual PD D id j b g').reverse = (decoWordAt PD j (!b)).map (D.selOf g') := by
  unfold stripDual decoWordAt
  cases b <;> simp [List.map_reverse, List.map_map, Function.comp_def, decoLetter_dual_dual]

/-- **The selections of a subdivision from an oracle value of the reference shape**: when the oracle value is the node
`(j, b)` under `g` followed by the genuine dual of the node under `g'`, its first letters are the far selections and its
last letters, read from the end, the dual selections, with the selected letters themselves. -/
theorem strip_sel_of_oracle (PD : DecoProgram) (D : DecoReading R) (j : ℕ) (b : Bool) (g g' : R.Perms) :
    ((decoWordAt PD j b).map (D.selOf g) ++ (decoWordAt PD j (!b)).map (D.selOf g')).take (PD.len j) =
        stripFar PD D id j b g ∧
      (((decoWordAt PD j b).map (D.selOf g) ++ (decoWordAt PD j (!b)).map (D.selOf g')).drop (PD.len j)).reverse =
        stripDual PD D id j b g' := by
  refine ⟨?_, ?_⟩
  · rw [List.take_left' (by simp)]
    simp [stripFar]
  · rw [List.drop_left' (by simp), ← stripDual_id_reverse, List.reverse_reverse]

end Handle

section DecoHandle

open SymPlGH.Record.Direct (CExpr CompressedExpansion OExpr portWordAt castTarget)

/-- **The strip handle over the decorated program** (Lemma 14.37): at a strip coupon whose oracle value is a
node `(j, b)` of the decorated program under an accumulated member `g` followed by a second node under `g'`, each
reference alone or followed by an explicit word (the split form `(j, b) · w₁ · (j', b') · w₂`), the stored
value of the node `(j, b)` at the top label `hC` of the child read off the tuple, with the members `hC * g` and `g'` at
the input port of the coupon, applied to the entries of the child; the output selected word is not read. At a node of
the empty word, and at the empty-node form `w₀ · (j, b) · (j', b') · w₁` of the oracle value, the stored value of the
entry of the identity of the input port at the twist (`compLVal`). -/
def stripSHD {d : ℕ} (code : R.Perms ↪ Fin d) (ws : SymPlGH.Record.Direct.WordProgram)
    (X : CompressedExpansion R.signature)
    (P : ProbeTables M hsize Λ val) (PD : DecoProgram) (D : DecoReading R) (O : ℕ → DecoSel R R.Perms)
    (nextPort : Fin R.letters → List (Fin R.letters) → List (Fin R.letters))
    (gateE : Fin R.letters → List (Fin R.letters) → R.Perms → P.LEntry)
    (idE : (Σ a : Fin R.letters, Fin (R.readerCount a)) → R.Perms → Fin M.blocks → P.Entry)
    (idLE : List (Fin R.letters) → R.Perms → P.LEntry)
    (f i₁ C _i₂ : CExpr R.signature) (y : List (Fin d)) (off : ℕ) (h : R.Perms) (_sv : DecoSel R R.Perms)
    (c : Fin M.blocks) (xC : Fin M.blocks → P.Entry) : P.Entry :=
  match f, O off with
  | .table _ s _, .cat (.ref j g b) (.ref _ g' _) =>
      if PD.len j = 0 then applyVal P (compLVal P (idLE ((portWordAt ws s).map X.letterOf) h) c) xC
      else applyVal P (stripMemo P PD D nextPort D.lo id id gateE idE
        (topC code C (((y.drop (nVars f)).drop (nVars i₁)).take (nVars C))) j b
        (topC code C (((y.drop (nVars f)).drop (nVars i₁)).take (nVars C)) * g) g'
        ((portWordAt ws s).map X.letterOf) h c) xC
  | .table _ s _, .cat (.cat (.ref j g b) (.lit _)) (.cat (.ref _ g' _) (.lit _)) =>
      if PD.len j = 0 then applyVal P (compLVal P (idLE ((portWordAt ws s).map X.letterOf) h) c) xC
      else applyVal P (stripMemo P PD D nextPort D.lo id id gateE idE
        (topC code C (((y.drop (nVars f)).drop (nVars i₁)).take (nVars C))) j b
        (topC code C (((y.drop (nVars f)).drop (nVars i₁)).take (nVars C)) * g) g'
        ((portWordAt ws s).map X.letterOf) h c) xC
  | .table _ s _, .cat (.lit _) (.cat (.ref _ _ _) (.cat (.ref _ _ _) (.lit _))) =>
      applyVal P (compLVal P (idLE ((portWordAt ws s).map X.letterOf) h) c) xC
  | _, _ => none

/-- **The decorated strip handle is the strip handle** at a strip coupon whose oracle value is the node `(j, b)` under
`g` followed by its genuine dual under `g'` and whose travelling word is the word of the node. -/
theorem stripSHD_eq {d : ℕ} (code : R.Perms ↪ Fin d) (ws : SymPlGH.Record.Direct.WordProgram)
    (X : CompressedExpansion R.signature)
    (P : ProbeTables M hsize Λ val) (PD : DecoProgram) (D : DecoReading R) (O : ℕ → DecoSel R R.Perms)
    (nextPort : Fin R.letters → List (Fin R.letters) → List (Fin R.letters))
    (stripOf : ℕ → SymPlGH.Record.Direct.Word → SymPlGH.Record.Direct.Word → Option (List (Fin R.letters)))
    (gateE : Fin R.letters → List (Fin R.letters) → R.Perms → P.LEntry)
    (idE : (Σ a : Fin R.letters, Fin (R.readerCount a)) → R.Perms → Fin M.blocks → P.Entry)
    (idLE : List (Fin R.letters) → R.Perms → P.LEntry)
    (l : ℕ) (s t : ℕ × Bool) (i₁ C i₂ : CExpr R.signature) (y : List (Fin d)) (off : ℕ) (h : R.Perms)
    (sv : DecoSel R R.Perms) (c : Fin M.blocks) (xC : Fin M.blocks → P.Entry) (j : ℕ) (b : Bool) (g g' : R.Perms)
    (hO : O off = .cat (.ref j g b) (.ref j g' (!b)))
    (hW : stripOf l (portWordAt ws s) (portWordAt ws t) = some (stripWord PD D.lo j b)) :
    stripSHD code ws X P PD D O nextPort gateE idE idLE (.table l s t) i₁ C i₂ y off h sv c xC =
      stripSH code ws X (decoAlg PD D) P O nextPort stripOf gateE idE idLE (.table l s t) i₁ C i₂ y off h sv c
        xC := by
  by_cases hj : PD.len j = 0
  · have h0 : stripWord PD D.lo j b = [] :=
      List.length_eq_zero_iff.mp ((length_stripWord (PD := PD) (wl := D.lo) j b).trans hj)
    unfold stripSHD
    simp only [stripSH]
    rw [hO]
    dsimp only
    rw [hW]
    dsimp only
    rw [ite_eq_left hj, ite_eq_left h0, applyVal_compLVal]
  have e1 : ((decoAlg PD D).den (O off)).take (PD.len j) = stripFar PD D id j b g := by
    rw [hO]
    exact (strip_sel_of_oracle PD D j b g g').1
  have hFm : SelWord.move (topC code C (((y.drop (nVars (S := R.signature) (.table l s t))).drop (nVars i₁)).take
      (nVars C))) (((decoAlg PD D).den (O off)).take (PD.len j)) = stripFar PD D id j b
        (topC code C (((y.drop (nVars (S := R.signature) (.table l s t))).drop (nVars i₁)).take (nVars C)) * g) := by
    rw [e1]
    simp only [stripFar, id]
    exact D.move_map_selOf _ g _
  rw [stripSH_eq_memo code ws X (decoAlg PD D) P O nextPort stripOf gateE idE idLE PD D D.lo id id l s t i₁ C i₂ y off
    h sv c xC j b _ g' hj hW hFm (by rw [hO]; exact (strip_sel_of_oracle PD D j b g g').2)]
  unfold stripSHD
  rw [hO]
  dsimp only
  rw [ite_eq_right hj]

/-- **The decorated strip handle in the hypotheses of the probe evaluator** (Lemma 14.37): the hypotheses
`ProbeHyps` for the strip handle `stripSH` over the decorated selected words give those for the decorated strip handle
`stripSHD`, when the oracle value at every strip coupon is a node of the decorated program followed by its genuine
dual, the node carrying the travelling word of the coupon. -/
theorem ProbeHyps.toDeco {d : ℕ} {ML : MultLines M hsize} {code : R.Perms ↪ Fin d} {hr : ∀ a, R.readerCount a ≤ d}
    {ws : SymPlGH.Record.Direct.WordProgram} {wp : CExpr R.signature → List ℕ} {PD : DecoProgram}
    {D : DecoReading R} {P : ProbeTables M hsize Λ val} {isLocal isLeafP : CExpr R.signature → Bool}
    {stripL : ℕ → Bool} {LH : CExpr R.signature → List (Fin d) → ℕ → R.Perms → P.LEntry}
    {PH : CExpr R.signature → List (Fin d) → ℕ → R.Perms → (decoAlg PD D).Sel → Fin M.blocks → P.Entry}
    {X : CompressedExpansion R.signature} {O : ℕ → (decoAlg PD D).Sel}
    {Q : CExpr R.signature → (decoAlg PD D).Sel → Prop} {K : ℕ}
    {couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R}
    {nextPort : Fin R.letters → List (Fin R.letters) → List (Fin R.letters)}
    {stripOf : ℕ → SymPlGH.Record.Direct.Word → SymPlGH.Record.Direct.Word → Option (List (Fin R.letters))}
    {gateE : Fin R.letters → List (Fin R.letters) → R.Perms → P.LEntry}
    {idE : (Σ a : Fin R.letters, Fin (R.readerCount a)) → R.Perms → Fin M.blocks → P.Entry}
    {idLE : List (Fin R.letters) → R.Perms → P.LEntry}
    (H : ProbeHyps ML code hr ws wp (decoAlg PD D) P isLocal (isStripC stripL) isLeafP LH
      (stripSH code ws X (decoAlg PD D) P O nextPort stripOf gateE idE idLE) PH X O Q K couponOut)
    (hQs : ∀ l s t σ, stripL l = true → Q (.table l s t) σ → ∃ j b g g',
      σ = DecoSel.cat (.ref j g b) (.ref j g' (!b)) ∧
        stripOf l (portWordAt ws s) (portWordAt ws t) = some (stripWord PD D.lo j b)) :
    ProbeHyps ML code hr ws wp (decoAlg PD D) P isLocal (isStripC stripL) isLeafP LH
      (stripSHD code ws X P PD D O nextPort gateE idE idLE) PH X O Q K couponOut where
  forced := H.forced
  couponLetters := H.couponLetters
  wordBound := H.wordBound
  localOut := H.localOut
  localRep := H.localRep
  leafRep := H.leafRep
  stripRep := by
    intro f i₁ C i₂ hloc hst hsw E ps hE hK ℓ y off hc hy hfit hw h sv svw hsv ev hl su hsu hgh col xC hxC
    cases f with
    | table l s t =>
        have hl₀ : stripL l = true := by
          cases i₁ with
          | identity a₁ =>
              cases i₂ with
              | identity a₂ => exact hst
              | _ => simp [isStripC] at hst
          | _ => simp [isStripC] at hst
        obtain ⟨j, b, g, g', hO, hW⟩ := hQs l s t (O off) hl₀ hfit.1.2
        rw [stripSHD_eq code ws X P PD D O nextPort stripOf gateE idE idLE l s t i₁ C i₂ y off h sv col xC j b g g' hO
          hW]
        exact H.stripRep _ i₁ C i₂ hloc hst hsw hE hK ℓ y off hc hy hfit hw h sv svw hsv ev hl su hsu hgh col xC hxC
    | _ => simp [isStripC] at hst
  bank := H.bank

end DecoHandle

end SymPlGH.Evaluation.Odd.Record

module

public import SymPlGH.Evaluation.Ordinary.Record.QTBitCells
public import SymPlGH.Evaluation.Ordinary.Record.Q.QSecCodes

/-!
# The offsets of the codes as a finite cell

A coupon is tabulated at the full list of labels of its incident faces; the signs of the transported generators
are read at the outer labels and the blocks of the tags, with the fixed changes of the sector at the blocks of type Q
(Lemma 17.27); the offsets read the label and the tags.

The offsets of a coupon depend on its bits at the configuration of its tags and the outer labels of its label path
(`uC`). The outer labels of an atom with at most two inputs are read from the label of its left face and its first two
input wires (`endLabel2`). So the offsets of the output and input positions of a code are a finite cell
(`offPairCell`), and with the offsets of the slots of its words (`offCell`) they are the offsets of the sector law
(`qCodeδ`) at every code whose tag references read one tuple and whose input references cover its input word
(`offPairCell_eq`, `qCellAt_offCell`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Odd.Record Strand LabelProp

namespace Ribbon

section Cells

variable {G : Type} [CommGroup G] [DecidableEq G] {N : ℕ} {W : Type}
  {L : PlanarCounting.Statement.ExactFieldPresentation} {Tb : TypedRecordTables L} (ρ : CompiledRoles Tb N W)
  [NeZero Tb.letters] {D : ℕ} [NeZero D] (tagTr : Fin D → G)
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction G J₀] (lineR : LineLetter N → Equiv.Perm J₀)
  (nb : Fin Tb.letters → ℕ) (isX : Fin Tb.letters → Prop) [DecidablePred isX]
  (δK : ∀ k : Fin (withReaders Tb.signature).coupons, Fin 2 × Fin 2 →
    Fin ((withReaders Tb.signature).output k).length ⊕ Fin ((withReaders Tb.signature).input k).length → Fin 2)
  (uC : Fin (withReaders Tb.signature).coupons → Config D → J₀ → J₀ → Fin 2 × Fin 2)
  (δcup : Fin Tb.letters → ℕ → Fin 2)

/-- **The label after the input wires** of an atom with an input word of length `m`, read from the label of its left
face and its first two input wires. -/
def endLabel2 (m : ℕ) (l : J₀) (v₀ v₁ : LabVal D (1 + 2 * N)) : J₀ :=
  wiresLabel (tagSteps tagTr) (codeTrOf lineR) l ([v₀, v₁].take m)

/-- **The offsets of the output and the input positions of an unreflected kind** at a configuration, the label of the
left face and the first two input wires. -/
def offPairCell (i : Fin ((withReaders Tb.signature).coupons + Tb.letters)) (τ : Config D) (l : J₀)
    (v₀ v₁ : LabVal D (1 + 2 * N)) : (ℕ → Fin 2) × (ℕ → Fin 2) :=
  Fin.addCases (motive := fun _ => (ℕ → Fin 2) × (ℕ → Fin 2))
    (fun k => (posOut (δK k (uC k τ l (endLabel2 tagTr lineR ((withReaders Tb.signature).input k).length l v₀ v₁))),
      posIn (δK k (uC k τ l (endLabel2 tagTr lineR ((withReaders Tb.signature).input k).length l v₀ v₁)))))
    (fun a' => (δcup a', fun _ => 0)) i

/-- **The cell of the offsets of the slots of a code**: the offsets of the positions of its kind, exchanged for a
reflected code, on the slots of its words. -/
def offCell (b : Bool) (i : Fin ((withReaders Tb.signature).coupons + Tb.letters)) (τ : Config D) (_l : J₀)
    (v₀ v₁ : LabVal D (1 + 2 * N)) : List (Option (Fin 2)) :=
  wordOff nb isX (qCodeWords ρ (b, i)).2
      (if b then (offPairCell tagTr lineR δK uC δcup i τ _l v₀ v₁).2
        else (offPairCell tagTr lineR δK uC δcup i τ _l v₀ v₁).1) ++
    wordOff nb isX (qCodeWords ρ (b, i)).1
      (if b then (offPairCell tagTr lineR δK uC δcup i τ _l v₀ v₁).1
        else (offPairCell tagTr lineR δK uC δcup i τ _l v₀ v₁).2)

/-- A list of length at most two is a prefix of its first two entries. -/
theorem take_getD2 {α : Type} (d : α) (vs : List α) (h : vs.length ≤ 2) :
    vs = [vs.getD 0 d, vs.getD 1 d].take vs.length := by
  match vs, h with
  | [], _ => rfl
  | [_], _ => rfl
  | [_, _], _ => rfl

/-- The configuration of tag references reading one tuple. -/
theorem refConfig_cond {kt : ℕ} (a b : Fin kt → Fin D) (r : TagRefs) (h1 : r.2.1.1 = r.1.1) (h2 : r.2.2.1 = r.1.1) :
    refConfig (List.ofFn a, List.ofFn b) r = refConfig (List.ofFn (cond r.1.1 b a), List.ofFn (cond r.1.1 b a)) r := by
  obtain ⟨⟨f, i⟩, ⟨f', i'⟩, ⟨f'', i''⟩⟩ := r
  simp only at h1 h2
  subst h1 h2
  cases f'' <;> rfl

variable {kt : ℕ}

end Cells

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord

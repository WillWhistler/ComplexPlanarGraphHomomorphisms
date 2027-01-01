module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenStripMemo
public import SymPlGH.Evaluation.Odd.Record.Even.EvenStripVal

/-!
# The strip handle at the lifts as a stored value

Lemma 14.37 (for every node of the decorated word the effect on a normalised incoming direction is stored,
memoised by node, true block, finite data at its ends, orientation and accumulated member of `G`), at the lifts of the
letters (Lemmas 13.25 and 14.24).

* `stripSHL_eq_memo`: the strip handle at the lifts is the stored value at the lifts of its node applied to the entries
  of the child, when the output selected word carries the far and dual selections of the node.
* `stripSHDL`: the strip handle at the lifts over the decorated program, reading the node and the accumulated members
  off the oracle value at the strip coupon, the far member moved by the top label of the child at the left lift of the
  output (Lemma 14.24: a reference has its member multiplied by the label carried to its own start lift);
  `stripSHDL_eq` identifies it with `stripSHL`, and `ProbeHypsL.toDeco` carries the hypotheses of the probe evaluator
  at the lifts from `stripSHL` to `stripSHDL`.
* `ProbeHyps.ofOneLift`: the hypotheses of the probe evaluator at one lift, with the forced lists and the letters of the
  coupon outputs, are the hypotheses of the probe evaluator (the converse of `ProbeHyps.toOneLift`).
* `stripSHDL_eq_split`, `stripSHDL_eq_empty`, `ProbeHypsL.toDecoSplit`: the same at the split form of the oracle
  value, each reference followed by an explicit word, at the empty-node form, and at the strip values of the typed
  oracle (`stripVal`).
* `stripSHDL_unit`: at the trivial lifts the decorated strip handle at the lifts is the decorated strip handle
  `stripSHD`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (DecoProgram DecoNode DecoLetter DecoWord Letter)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}

/-! ## The strip handle at the lifts as a stored value -/

section HandleL

open SymPlGH.Record.Direct (CExpr CompressedExpansion portWordAt)

variable {R₀ : RecordDatum L} {H : Type} [Group H] {readers : Fin R₀.letters → ℕ} {d : ℕ}

/-- **The strip handle at the lifts is the stored value at the lifts of its node at the entries of the child**
(Lemmas 13.25, 14.24 and 14.37): at a strip coupon whose travelling word is the word of the node `(j, b)`, a
nonempty word, and whose output selected word carries the far selections of the node under `g` and, read from the end,
its dual selections under `g'`, the stored value at the lifts is taken at the top label of the child at its right lift
and at the left lift `lam` of the output of the child, the middle letters of the output selected word read at the right
lift moved past the reversed dual word. -/
theorem stripSHL_eq_memo (code : R.Perms ↪ Fin d) (act : H → R.Perms → R.Perms) (inProgram outP : CExpr R₀.signature → H)
    (ws : SymPlGH.Record.Direct.WordProgram) (X : CompressedExpansion R₀.signature)
    {mv : R.Perms → H → List (Σ a : Fin R₀.letters, Fin (readers a)) → List (Σ a : Fin R₀.letters, Fin (readers a))}
    (AL : LiftSelAlg R₀.letters readers R.Perms H mv) (P : ProbeTables M hsize Λ val) (lift : Fin R₀.letters → H)
    (far dualL : Fin R₀.letters → Fin R₀.letters)
    (nextPort : Fin R₀.letters → List (Fin R₀.letters) → List (Fin R₀.letters))
    (stripOf : ℕ → SymPlGH.Record.Direct.Word → SymPlGH.Record.Direct.Word → Option (List (Fin R₀.letters)))
    (gateEL : Fin R₀.letters → List (Fin R₀.letters) → H → R.Perms → H → P.LEntry)
    (idEL : (Σ a : Fin R₀.letters, Fin (readers a)) → R.Perms → H → H → Fin M.blocks → P.Entry)
    (idLEL : List (Fin R₀.letters) → H → R.Perms → H → P.LEntry) (PD : DecoProgram) (D : DecoReading R)
    (wl : Letter → Fin R₀.letters)
    (sF sD : (Σ a : Fin R.letters, Fin (R.readerCount a)) → (Σ b : Fin R₀.letters, Fin (readers b)))
    (l : ℕ) (s₀ t : ℕ × Bool) (i₁ C i₂ : CExpr R₀.signature) (y : List (Fin d)) (off : ℕ) (ρ : H) (h : R.Perms)
    (s : H) (sv : AL.Sel) (c : Fin M.blocks) (xC : Fin M.blocks → P.Entry) (j : ℕ) (b : Bool) (g g' : R.Perms)
    (lam : H) (hj : PD.len j ≠ 0)
    (hW : stripOf l (portWordAt ws s₀) (portWordAt ws t) = some (stripWord PD wl j b))
    (hF : (AL.den sv).take (PD.len j) = stripFar PD D sF j b g)
    (hD : ((AL.den sv).drop ((AL.den sv).length - PD.len j)).reverse = stripDual PD D sD j b g')
    (hlam : lam = leftLift lift ((((AL.den sv).drop (PD.len j)).take ((AL.den sv).length - PD.len j - PD.len j)).map
      Sigma.fst) (leftLift lift ((stripWord PD wl j b).map dualL).reverse ρ)) :
    stripSHL code act inProgram outP ws X AL P lift far dualL nextPort stripOf gateEL idEL idLEL (.table l s₀ t) i₁ C i₂ y
        off ρ h s sv c xC =
      applyVal P (stripMemoL P PD D nextPort wl (fun a _ => far a) (fun a _ => dualL a) (fun Q => Q) lift sF sD
        gateEL idEL
        (topCL code act inProgram outP C (((y.drop (nVars (S := R₀.signature) (.table l s₀ t))).drop (nVars i₁)).take
          (nVars C)) (permLift (outP i₂) ρ))
        j b g g' ((portWordAt ws s₀).map X.letterOf) lam ρ h s c) xC := by
  have hne : stripWord PD wl j b ≠ [] := fun h0 =>
    hj (by rw [← length_stripWord (PD := PD) (wl := wl) j b, h0, List.length_nil])
  have hB : PortNest.nestBottom (fun a _ => dualL a) nextPort lift (stripWord PD wl j b)
      ((portWordAt ws s₀).map X.letterOf) ρ = leftLift lift ((stripWord PD wl j b).map dualL).reverse ρ := by
    rw [PortNest.nestBottom_eq, lettersAt_const]
  unfold stripSHL
  try dsimp only
  rw [hW]
  dsimp only
  rw [ite_eq_right hne, length_stripWord, hF, hD, PortNest.stripEL_eq_stripELF, applyVal_stripMemoL, hB, ← hlam]

end HandleL

/-! ## The strip handle at the lifts over the decorated program -/

section DecoHandleL

open SymPlGH.Record.Direct (CExpr CompressedExpansion OExpr portWordAt castTarget)

variable {R₀ : RecordDatum L} {H : Type} [Group H] {readers : Fin R₀.letters → ℕ} {d : ℕ}

/-- **The strip handle at the lifts over the decorated program** (Lemmas 13.25, 14.24 and 14.37): at a strip coupon
whose oracle value is a node `(j, b)` of the decorated program under an accumulated member `g` followed by a second
node under `g'`, each reference alone or followed by an explicit word (the split form `(j, b) · w₁ · (j', b') · w₂`),
read at the right lift `ρ`, the label `h` and the twist `s`: the stored value at the lifts of the node `(j, b)` at the
top label `tC` of the child read off the tuple at the right lift of the child, the far member `g` moved by `tC` at the
left lift of the output carried to the start lift `refL j b` of the reference (`act ((refL j b)⁻¹ * λ) tC * g`, as a
reference moves at a lift), the dual member `g'`, the left lift of the output of the child read off the permutations of
the outputs (`outP`) and the input port of the coupon, applied to the entries of the child; the output selected word is
not read. At a node of the empty word, the stored value of the entry of the
identity of the input port at `(ρ, h, s)` (`compLVal`), as at the empty-node form `w₀ · (j, b) · (j', b') · w₁` of the
oracle value. -/
def stripSHDL (code : R.Perms ↪ Fin d) (act : H → R.Perms → R.Perms) (inProgram outP : CExpr R₀.signature → H)
    (ws : SymPlGH.Record.Direct.WordProgram) (X : CompressedExpansion R₀.signature)
    {mv : R.Perms → H → List (Σ a : Fin R₀.letters, Fin (readers a)) → List (Σ a : Fin R₀.letters, Fin (readers a))}
    (AL : LiftSelAlg R₀.letters readers R.Perms H mv) (P : ProbeTables M hsize Λ val) (PD : DecoProgram)
    (D : DecoReading R) (O : ℕ → DecoSel R R.Perms) (lift : Fin R₀.letters → H)
    (far dualL : Fin R₀.letters → Fin R₀.letters)
    (nextPort : Fin R₀.letters → List (Fin R₀.letters) → List (Fin R₀.letters)) (wl : Letter → Fin R₀.letters)
    (sF sD : (Σ a : Fin R.letters, Fin (R.readerCount a)) → (Σ b : Fin R₀.letters, Fin (readers b)))
    (refL : ℕ → Bool → H) (gateEL : Fin R₀.letters → List (Fin R₀.letters) → H → R.Perms → H → P.LEntry)
    (idEL : (Σ a : Fin R₀.letters, Fin (readers a)) → R.Perms → H → H → Fin M.blocks → P.Entry)
    (idLEL : List (Fin R₀.letters) → H → R.Perms → H → P.LEntry)
    (f i₁ C i₂ : CExpr R₀.signature) (y : List (Fin d)) (off : ℕ) (ρ : H) (h : R.Perms) (s : H) (_sv : AL.Sel)
    (c : Fin M.blocks) (xC : Fin M.blocks → P.Entry) : P.Entry :=
  match f, O off with
  | .table _ s₀ _, .cat (.ref j g b) (.ref _ g' _) =>
      if PD.len j = 0 then applyVal P (compLVal P (idLEL ((portWordAt ws s₀).map X.letterOf) ρ h s) c) xC
      else applyVal P (stripMemoL P PD D nextPort wl (fun a _ => far a) (fun a _ => dualL a) (fun Q => Q) lift sF sD
        gateEL idEL (topCL code act inProgram outP C (((y.drop (nVars f)).drop (nVars i₁)).take (nVars C))
          (permLift (outP i₂) ρ)) j b
        (act ((refL j b)⁻¹ * permLift (outP (.comp f (.tensor i₁ (.tensor C i₂)))) ρ)
          (topCL code act inProgram outP C (((y.drop (nVars f)).drop (nVars i₁)).take (nVars C))
            (permLift (outP i₂) ρ)) * g) g'
        ((portWordAt ws s₀).map X.letterOf) (permLift (outP C) (permLift (outP i₂) ρ)) ρ h s c) xC
  | .table _ s₀ _, .cat (.cat (.ref j g b) (.lit _)) (.cat (.ref _ g' _) (.lit _)) =>
      if PD.len j = 0 then applyVal P (compLVal P (idLEL ((portWordAt ws s₀).map X.letterOf) ρ h s) c) xC
      else applyVal P (stripMemoL P PD D nextPort wl (fun a _ => far a) (fun a _ => dualL a) (fun Q => Q) lift sF sD
        gateEL idEL (topCL code act inProgram outP C (((y.drop (nVars f)).drop (nVars i₁)).take (nVars C))
          (permLift (outP i₂) ρ)) j b
        (act ((refL j b)⁻¹ * permLift (outP (.comp f (.tensor i₁ (.tensor C i₂)))) ρ)
          (topCL code act inProgram outP C (((y.drop (nVars f)).drop (nVars i₁)).take (nVars C))
            (permLift (outP i₂) ρ)) * g) g'
        ((portWordAt ws s₀).map X.letterOf) (permLift (outP C) (permLift (outP i₂) ρ)) ρ h s c) xC
  | .table _ s₀ _, .cat (.lit _) (.cat (.ref _ _ _) (.cat (.ref _ _ _) (.lit _))) =>
      applyVal P (compLVal P (idLEL ((portWordAt ws s₀).map X.letterOf) ρ h s) c) xC
  | _, _ => none

/-- **The decorated strip handle at the lifts is the strip handle at the lifts** at a strip coupon whose oracle value is
the node `(j, b)` under `g` followed by its genuine dual under `g'`, whose travelling word is the word of the node,
whose output selected word carries the far selections of the node under the moved far member and, read from the end,
its dual selections under `g'`, and whose child output starts at the left lift of the middle letters of the output
selected word read at the right lift moved past the reversed dual word. -/
theorem stripSHDL_eq (code : R.Perms ↪ Fin d) (act : H → R.Perms → R.Perms) (inProgram outP : CExpr R₀.signature → H)
    (ws : SymPlGH.Record.Direct.WordProgram) (X : CompressedExpansion R₀.signature)
    {mv : R.Perms → H → List (Σ a : Fin R₀.letters, Fin (readers a)) → List (Σ a : Fin R₀.letters, Fin (readers a))}
    (AL : LiftSelAlg R₀.letters readers R.Perms H mv) (P : ProbeTables M hsize Λ val) (PD : DecoProgram)
    (D : DecoReading R) (O : ℕ → DecoSel R R.Perms) (lift : Fin R₀.letters → H)
    (far dualL : Fin R₀.letters → Fin R₀.letters)
    (nextPort : Fin R₀.letters → List (Fin R₀.letters) → List (Fin R₀.letters)) (wl : Letter → Fin R₀.letters)
    (sF sD : (Σ a : Fin R.letters, Fin (R.readerCount a)) → (Σ b : Fin R₀.letters, Fin (readers b)))
    (refL : ℕ → Bool → H)
    (stripOf : ℕ → SymPlGH.Record.Direct.Word → SymPlGH.Record.Direct.Word → Option (List (Fin R₀.letters)))
    (gateEL : Fin R₀.letters → List (Fin R₀.letters) → H → R.Perms → H → P.LEntry)
    (idEL : (Σ a : Fin R₀.letters, Fin (readers a)) → R.Perms → H → H → Fin M.blocks → P.Entry)
    (idLEL : List (Fin R₀.letters) → H → R.Perms → H → P.LEntry)
    (l : ℕ) (s₀ t : ℕ × Bool) (i₁ C i₂ : CExpr R₀.signature) (y : List (Fin d)) (off : ℕ) (ρ : H) (h : R.Perms)
    (s : H) (sv : AL.Sel) (c : Fin M.blocks) (xC : Fin M.blocks → P.Entry) (j : ℕ) (b : Bool) (g g' : R.Perms)
    (hO : O off = .cat (.ref j g b) (.ref j g' (!b)))
    (hW : stripOf l (portWordAt ws s₀) (portWordAt ws t) = some (stripWord PD wl j b))
    (hF : (AL.den sv).take (PD.len j) = stripFar PD D sF j b
      (act ((refL j b)⁻¹ * permLift (outP (.comp (.table l s₀ t) (.tensor i₁ (.tensor C i₂)))) ρ)
        (topCL code act inProgram outP C (((y.drop (nVars (S := R₀.signature) (.table l s₀ t))).drop (nVars i₁)).take
          (nVars C)) (permLift (outP i₂) ρ)) * g))
    (hD : ((AL.den sv).drop ((AL.den sv).length - PD.len j)).reverse = stripDual PD D sD j b g')
    (hlam : permLift (outP C) (permLift (outP i₂) ρ) =
      leftLift lift ((((AL.den sv).drop (PD.len j)).take ((AL.den sv).length - PD.len j - PD.len j)).map Sigma.fst)
        (leftLift lift ((stripWord PD wl j b).map dualL).reverse ρ)) :
    stripSHDL code act inProgram outP ws X AL P PD D O lift far dualL nextPort wl sF sD refL gateEL idEL idLEL
        (.table l s₀ t) i₁ C i₂ y off ρ h s sv c xC =
      stripSHL code act inProgram outP ws X AL P lift far dualL nextPort stripOf gateEL idEL idLEL (.table l s₀ t) i₁ C i₂ y
        off ρ h s sv c xC := by
  by_cases hj : PD.len j = 0
  · have h0 : stripWord PD wl j b = [] :=
      List.length_eq_zero_iff.mp ((length_stripWord (PD := PD) (wl := wl) j b).trans hj)
    unfold stripSHDL stripSHL
    rw [hO]
    dsimp only
    rw [hW]
    dsimp only
    rw [ite_eq_left hj, ite_eq_left h0, applyVal_compLVal]
  rw [stripSHL_eq_memo code act inProgram outP ws X AL P lift far dualL nextPort stripOf gateEL idEL idLEL PD D wl sF sD l s₀
    t i₁ C i₂ y off ρ h s sv c xC j b _ g' _ hj hW hF hD hlam]
  unfold stripSHDL
  rw [hO]
  dsimp only
  rw [ite_eq_right hj]

/-- **The decorated strip handle at the lifts is the strip handle at the lifts at the split form** of the oracle value:
as `stripSHDL_eq`, at a strip coupon whose oracle value is the node `(j, b)` under `g` followed by an explicit word,
then a node under `g'` followed by an explicit word; the node `(j, b)` carries the travelling word of the coupon. -/
theorem stripSHDL_eq_split (code : R.Perms ↪ Fin d) (act : H → R.Perms → R.Perms) (inProgram outP : CExpr R₀.signature → H)
    (ws : SymPlGH.Record.Direct.WordProgram) (X : CompressedExpansion R₀.signature)
    {mv : R.Perms → H → List (Σ a : Fin R₀.letters, Fin (readers a)) → List (Σ a : Fin R₀.letters, Fin (readers a))}
    (AL : LiftSelAlg R₀.letters readers R.Perms H mv) (P : ProbeTables M hsize Λ val) (PD : DecoProgram)
    (D : DecoReading R) (O : ℕ → DecoSel R R.Perms) (lift : Fin R₀.letters → H)
    (far dualL : Fin R₀.letters → Fin R₀.letters)
    (nextPort : Fin R₀.letters → List (Fin R₀.letters) → List (Fin R₀.letters)) (wl : Letter → Fin R₀.letters)
    (sF sD : (Σ a : Fin R.letters, Fin (R.readerCount a)) → (Σ b : Fin R₀.letters, Fin (readers b)))
    (refL : ℕ → Bool → H)
    (stripOf : ℕ → SymPlGH.Record.Direct.Word → SymPlGH.Record.Direct.Word → Option (List (Fin R₀.letters)))
    (gateEL : Fin R₀.letters → List (Fin R₀.letters) → H → R.Perms → H → P.LEntry)
    (idEL : (Σ a : Fin R₀.letters, Fin (readers a)) → R.Perms → H → H → Fin M.blocks → P.Entry)
    (idLEL : List (Fin R₀.letters) → H → R.Perms → H → P.LEntry)
    (l : ℕ) (s₀ t : ℕ × Bool) (i₁ C i₂ : CExpr R₀.signature) (y : List (Fin d)) (off : ℕ) (ρ : H) (h : R.Perms)
    (s : H) (sv : AL.Sel) (c : Fin M.blocks) (xC : Fin M.blocks → P.Entry) (j j' : ℕ) (b b' : Bool)
    (g g' : R.Perms) (w₁ w₂ : SelWord R)
    (hO : O off = .cat (.cat (.ref j g b) (.lit w₁)) (.cat (.ref j' g' b') (.lit w₂)))
    (hW : stripOf l (portWordAt ws s₀) (portWordAt ws t) = some (stripWord PD wl j b))
    (hF : (AL.den sv).take (PD.len j) = stripFar PD D sF j b
      (act ((refL j b)⁻¹ * permLift (outP (.comp (.table l s₀ t) (.tensor i₁ (.tensor C i₂)))) ρ)
        (topCL code act inProgram outP C (((y.drop (nVars (S := R₀.signature) (.table l s₀ t))).drop (nVars i₁)).take
          (nVars C)) (permLift (outP i₂) ρ)) * g))
    (hD : ((AL.den sv).drop ((AL.den sv).length - PD.len j)).reverse = stripDual PD D sD j b g')
    (hlam : permLift (outP C) (permLift (outP i₂) ρ) =
      leftLift lift ((((AL.den sv).drop (PD.len j)).take ((AL.den sv).length - PD.len j - PD.len j)).map Sigma.fst)
        (leftLift lift ((stripWord PD wl j b).map dualL).reverse ρ)) :
    stripSHDL code act inProgram outP ws X AL P PD D O lift far dualL nextPort wl sF sD refL gateEL idEL idLEL
        (.table l s₀ t) i₁ C i₂ y off ρ h s sv c xC =
      stripSHL code act inProgram outP ws X AL P lift far dualL nextPort stripOf gateEL idEL idLEL (.table l s₀ t) i₁ C i₂ y
        off ρ h s sv c xC := by
  by_cases hj : PD.len j = 0
  · have h0 : stripWord PD wl j b = [] :=
      List.length_eq_zero_iff.mp ((length_stripWord (PD := PD) (wl := wl) j b).trans hj)
    unfold stripSHDL stripSHL
    rw [hO]
    dsimp only
    rw [hW]
    dsimp only
    rw [ite_eq_left hj, ite_eq_left h0, applyVal_compLVal]
  rw [stripSHL_eq_memo code act inProgram outP ws X AL P lift far dualL nextPort stripOf gateEL idEL idLEL PD D wl sF sD l s₀
    t i₁ C i₂ y off ρ h s sv c xC j b _ g' _ hj hW hF hD hlam]
  unfold stripSHDL
  rw [hO]
  dsimp only
  rw [ite_eq_right hj]

/-- **The decorated strip handle at the lifts is the strip handle at the lifts at the empty-node form** of the oracle
value: at a strip coupon whose oracle value is an explicit word, then the node `(j, b)` of the empty word and a second
reference, then an explicit word, the node carrying the travelling word of the coupon, both are the stored value of the
identity of the input port. -/
theorem stripSHDL_eq_empty (code : R.Perms ↪ Fin d) (act : H → R.Perms → R.Perms) (inProgram outP : CExpr R₀.signature → H)
    (ws : SymPlGH.Record.Direct.WordProgram) (X : CompressedExpansion R₀.signature)
    {mv : R.Perms → H → List (Σ a : Fin R₀.letters, Fin (readers a)) → List (Σ a : Fin R₀.letters, Fin (readers a))}
    (AL : LiftSelAlg R₀.letters readers R.Perms H mv) (P : ProbeTables M hsize Λ val) (PD : DecoProgram)
    (D : DecoReading R) (O : ℕ → DecoSel R R.Perms) (lift : Fin R₀.letters → H)
    (far dualL : Fin R₀.letters → Fin R₀.letters)
    (nextPort : Fin R₀.letters → List (Fin R₀.letters) → List (Fin R₀.letters)) (wl : Letter → Fin R₀.letters)
    (sF sD : (Σ a : Fin R.letters, Fin (R.readerCount a)) → (Σ b : Fin R₀.letters, Fin (readers b)))
    (refL : ℕ → Bool → H)
    (stripOf : ℕ → SymPlGH.Record.Direct.Word → SymPlGH.Record.Direct.Word → Option (List (Fin R₀.letters)))
    (gateEL : Fin R₀.letters → List (Fin R₀.letters) → H → R.Perms → H → P.LEntry)
    (idEL : (Σ a : Fin R₀.letters, Fin (readers a)) → R.Perms → H → H → Fin M.blocks → P.Entry)
    (idLEL : List (Fin R₀.letters) → H → R.Perms → H → P.LEntry)
    (l : ℕ) (s₀ t : ℕ × Bool) (i₁ C i₂ : CExpr R₀.signature) (y : List (Fin d)) (off : ℕ) (ρ : H) (h : R.Perms)
    (s : H) (sv : AL.Sel) (c : Fin M.blocks) (xC : Fin M.blocks → P.Entry) (j j' : ℕ) (b b' : Bool)
    (g g' : R.Perms) (w₀ w₁ : SelWord R)
    (hO : O off = .cat (.lit w₀) (.cat (.ref j g b) (.cat (.ref j' g' b') (.lit w₁)))) (hj : PD.len j = 0)
    (hW : stripOf l (portWordAt ws s₀) (portWordAt ws t) = some (stripWord PD wl j b))
 :
    stripSHDL code act inProgram outP ws X AL P PD D O lift far dualL nextPort wl sF sD refL gateEL idEL idLEL
        (.table l s₀ t) i₁ C i₂ y off ρ h s sv c xC =
      stripSHL code act inProgram outP ws X AL P lift far dualL nextPort stripOf gateEL idEL idLEL (.table l s₀ t) i₁ C i₂ y
        off ρ h s sv c xC := by
  have h0 : stripWord PD wl j b = [] :=
    List.length_eq_zero_iff.mp ((length_stripWord (PD := PD) (wl := wl) j b).trans hj)
  unfold stripSHDL stripSHL
  rw [hO]
  dsimp only
  rw [hW]
  dsimp only
  rw [ite_eq_left h0, applyVal_compLVal]

open SymPlGH.Record.Direct in
/-- **The decorated strip handle at the lifts in the hypotheses of the probe evaluator at the
lifts** (Lemmas 13.25, 14.24 and 14.37): the hypotheses `ProbeHypsL` for the strip handle at the
lifts `stripSHL` give those for the decorated
strip handle at the lifts `stripSHDL`, when the oracle value at every strip coupon is a node of the decorated program
followed by its genuine dual, the node carrying the travelling word of the coupon (`hQs`), the strip coupons expand to
the read gates of their words at input ports of the class `portOK` (as for `stripSHL_rep`), the permutations `outP` are
those of the output words, and the output selected word of every strip node read at the lifts from an input selected
word carries at its two ends the far selections of the node of its oracle value under the far member moved by the top
label of the child, and the dual selections under the dual member (`hsel`). -/
theorem ProbeHypsL.toDeco {code : R.Perms ↪ Fin d} {act : H → R.Perms → R.Perms} {inProgram outP : CExpr R₀.signature → H}
    {hr : ∀ a, R.readerCount a ≤ d} {hrL : ∀ a, readers a ≤ d} {ws : WordProgram} {wp : CExpr R₀.signature → List ℕ}
    {PD : DecoProgram} {D : DecoReading R} {lift : Fin R₀.letters → H}
    {mv : R.Perms → H → List (Σ a : Fin R₀.letters, Fin (readers a)) → List (Σ a : Fin R₀.letters, Fin (readers a))}
    {AL : LiftSelAlg R₀.letters readers R.Perms H mv} {P : ProbeTables M hsize Λ val}
    {isLocal isLeafP : CExpr R₀.signature → Bool} {stripL : ℕ → Bool}
    {LH : CExpr R₀.signature → List (Fin d) → ℕ → H → R.Perms → H → P.LEntry}
    {PH : CExpr R₀.signature → List (Fin d) → ℕ → H → R.Perms → H → AL.Sel → Fin M.blocks → P.Entry}
    {X : CompressedExpansion R₀.signature} {O : ℕ → (decoAlg PD D).Sel}
    {Q : CExpr R₀.signature → (decoAlg PD D).Sel → Prop} {K : ℕ}
    {Cons : H → ∀ {u v : List (Fin R₀.letters)} (e : Expr R₀.signature u v), Expr.Labels R.Perms readers e → Prop}
    {outSelL : H → ∀ {u v : List (Fin R₀.letters)} (e : Expr R₀.signature u v), Expr.Labels R.Perms readers e →
      List (Σ a : Fin R₀.letters, Fin (readers a)) → List (Σ a : Fin R₀.letters, Fin (readers a))}
    {ty : List (Fin R₀.letters) → H → List (Fin R.letters)}
    {tySel : List (Σ a : Fin R₀.letters, Fin (readers a)) → H → SelWord R}
    {prowL : H → ∀ {u v : List (Fin R₀.letters)} (e : Expr R₀.signature u v), Expr.Labels R.Perms readers e →
      R.Perms → H → ∀ tv : List (Σ a : Fin R₀.letters, Fin (readers a)), tv.map Sigma.fst = v → Fin M.blocks → M.PRow}
    {lmatL : H → ∀ {u v : List (Fin R₀.letters)} (e : Expr R₀.signature u v), Expr.Labels R.Perms readers e →
      R.Perms → H → M.LMat}
    {far dualL : Fin R₀.letters → Fin R₀.letters}
    {nextPort : Fin R₀.letters → List (Fin R₀.letters) → List (Fin R₀.letters)}
    {stripOf : ℕ → Word → Word → Option (List (Fin R₀.letters))}
    {gateEL : Fin R₀.letters → List (Fin R₀.letters) → H → R.Perms → H → P.LEntry}
    {idEL : (Σ a : Fin R₀.letters, Fin (readers a)) → R.Perms → H → H → Fin M.blocks → P.Entry}
    {idLEL : List (Fin R₀.letters) → H → R.Perms → H → P.LEntry} {wl : Letter → Fin R₀.letters}
    {sF sD : (Σ a : Fin R.letters, Fin (R.readerCount a)) → (Σ b : Fin R₀.letters, Fin (readers b))}
    {refL : ℕ → Bool → H}
    (HL : ProbeHypsL code hr hrL outP ws wp (decoAlg PD D) lift AL P isLocal (isStripC stripL) isLeafP LH
      (stripSHL code act inProgram outP ws X AL P lift far dualL nextPort stripOf gateEL idEL idLEL) PH X O Q K Cons outSelL
      ty tySel prowL lmatL)
    (hQs : ∀ l s t σ, stripL l = true → Q (.table l s t) σ → ∃ j b g g',
      σ = DecoSel.cat (.ref j g b) (.ref j g' (!b)) ∧
        stripOf l (portWordAt ws s) (portWordAt ws t) = some (stripWord PD wl j b))
    (portOK : List (Fin R₀.letters) → List (Fin R₀.letters) → Prop)
    (hport : ∀ a W Q', portOK (a :: W) Q' → portOK W (nextPort a Q') ∧ (nextPort a Q').length = Q'.length)
    (gate : ∀ (a : Fin R₀.letters) (Q' : List (Fin R₀.letters)),
      Expr R₀.signature Q' ([far a] ++ (nextPort a Q' ++ [dualL a])))
    (hX : ∀ l us vs e, stripL l = true → X.table l us vs = some e → ∃ W, stripOf l us vs = some W ∧
      ∃ hv : W.map far ++ (innerPort nextPort W (us.map X.letterOf) ++ (W.map dualL).reverse) = vs.map X.letterOf,
        e = castTarget hv (readFold far dualL nextPort gate W (us.map X.letterOf)))
    (hportX : ∀ l us vs e W, stripL l = true → X.table l us vs = some e → stripOf l us vs = some W →
      portOK W (us.map X.letterOf))
    (houtP : ∀ (c : CExpr R₀.signature) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
      CExpr.expandVars X ws c = some (E, ps) → outP c = wordPerm lift E.2.1)
    (hsel : ∀ (l : ℕ) (s₀ t a₁ a₂ : ℕ × Bool) (C : CExpr R₀.signature), stripL l = true →
      StripWords ws (.comp (.table l s₀ t) (.tensor (.identity a₁) (.tensor C (.identity a₂)))) →
      ∀ {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
      CExpr.expandVars X ws (.comp (.table l s₀ t) (.tensor (.identity a₁) (.tensor C (.identity a₂)))) =
        some (E, ps) →
      ∀ (ρ : H) (ℓ : Expr.Labels R.Perms readers E.2.2) (y : List (Fin d)) (off : ℕ), Cons ρ E.2.2 ℓ →
      Agrees code hrL E.2.2 ℓ ps y →
      OracleFits wp (decoAlg PD D) O Q (.comp (.table l s₀ t) (.tensor (.identity a₁) (.tensor C (.identity a₂))))
        off →
      Agrees code hrL E.2.2 ℓ (wordCoords ws X wp (.comp (.table l s₀ t) (.tensor (.identity a₁)
        (.tensor C (.identity a₂)))))
        (oracleTurns hr (decoAlg PD D) O (.comp (.table l s₀ t) (.tensor (.identity a₁) (.tensor C (.identity a₂))))
          off) →
      ∀ (h : R.Perms) (su : List (Σ a : Fin R₀.letters, Fin (readers a))), su.map Sigma.fst = E.1 →
      ∀ (j : ℕ) (b : Bool) (g g' : R.Perms), O off = DecoSel.cat (.ref j g b) (.ref j g' (!b)) →
      (outSelL ρ E.2.2 ℓ (mv h (leftLift lift E.1 ρ) su)).take (PD.len j) = stripFar PD D sF j b
        (act ((refL j b)⁻¹ * permLift (outP (.comp (.table l s₀ t) (.tensor (.identity a₁)
          (.tensor C (.identity a₂))))) ρ)
          (topCL code act inProgram outP C (((y.drop (nVars (S := R₀.signature) (.table l s₀ t))).drop
            (nVars (S := R₀.signature) (.identity a₁))).take (nVars C)) (permLift (outP (.identity a₂)) ρ)) * g) ∧
      ((outSelL ρ E.2.2 ℓ (mv h (leftLift lift E.1 ρ) su)).drop
        ((outSelL ρ E.2.2 ℓ (mv h (leftLift lift E.1 ρ) su)).length - PD.len j)).reverse = stripDual PD D sD j b g') :
    ProbeHypsL code hr hrL outP ws wp (decoAlg PD D) lift AL P isLocal (isStripC stripL) isLeafP LH
      (stripSHDL code act inProgram outP ws X AL P PD D O lift far dualL nextPort wl sF sD refL gateEL idEL idLEL) PH X O Q K
      Cons outSelL ty tySel prowL lmatL where
  wordBound := HL.wordBound
  localOut := HL.localOut
  localRep := HL.localRep
  leafRep := HL.leafRep
  stripRep := by
    intro f i₁ C i₂ hloc hst hsw E ps hE hK ρ ℓ y off hc hy hfit hw h s sv svw hsv ev hl su hsu hgh col xC hxC
    cases f with
    | table l s₀ t =>
      cases i₁ with
      | identity a₁ =>
        cases i₂ with
        | identity a₂ =>
          have hl₀ : stripL l = true := hst
          obtain ⟨j, b, g, g', hO, hW⟩ := hQs l s₀ t (O off) hl₀ hfit.1.2
          obtain ⟨W, vC, eC, psC, hSW, hC, -, -, hA₂, -, -, rfl⟩ :=
            stripNode_facts portOK hport far dualL gate stripL hX hportX hl₀ hsw hE
          have hWj : W = stripWord PD wl j b := Option.some.inj (hSW.symm.trans hW)
          subst hWj
          obtain ⟨hF, hD⟩ := hsel l s₀ t a₁ a₂ C hl₀ hsw hE ρ ℓ y off hc hy hfit hw h su hsu j b g g' hO
          rw [← hgh] at hF hD
          have hlen : (stripWord PD wl j b).length = PD.len j := length_stripWord j b
          have hlet : svw.map Sigma.fst =
              (stripWord PD wl j b).map far ++ (vC ++ ((stripWord PD wl j b).map dualL).reverse) := ev
          have hsvl : svw.length = PD.len j + (vC.length + PD.len j) := by
            have := congrArg List.length hlet
            simpa [hlen] using this
          have hmid : (((svw.drop (PD.len j)).take (svw.length - PD.len j - PD.len j)).map Sigma.fst) = vC := by
            rw [show svw.length - PD.len j - PD.len j = vC.length by omega, List.map_take, List.map_drop, hlet,
              List.drop_left' (by simp [hlen]), List.take_left' rfl]
          have hoC := houtP C hC
          have hoi : outP (.identity a₂) = wordPerm lift ((portWordAt ws a₂).map X.letterOf) :=
            houtP (.identity a₂) (E := ⟨_, _, Expr.id ((portWordAt ws a₂).map X.letterOf)⟩) (ps := []) rfl
          have hlam : permLift (outP C) (permLift (outP (.identity a₂)) ρ) =
              leftLift lift ((((AL.den sv).drop (PD.len j)).take ((AL.den sv).length - PD.len j - PD.len j)).map
                Sigma.fst) (leftLift lift ((stripWord PD wl j b).map dualL).reverse ρ) := by
            rw [hsv, hmid, hoC, hoi, hA₂]
            rfl
          rw [stripSHDL_eq code act inProgram outP ws X AL P PD D O lift far dualL nextPort wl sF sD refL stripOf gateEL idEL
            idLEL l s₀ t (.identity a₁) C (.identity a₂) y off ρ h s sv col xC j b g g' hO hW (by rw [hsv]; exact hF)
            (by rw [hsv]; exact hD) hlam]
          exact HL.stripRep _ _ C _ hloc hst hsw hE hK ρ ℓ y off hc hy hfit hw h s sv svw hsv ev hl su hsu hgh col xC
            hxC
        | _ => simp [isStripC] at hst
      | _ => simp [isStripC] at hst
    | _ => simp [isStripC] at hst
  bank := HL.bank

open SymPlGH.Record.Direct in
/-- **The decorated strip handle at the lifts in the hypotheses of the probe evaluator at the lifts, at the strip
values of the typed oracle** (Lemmas 13.25, 14.24 and 14.37): as `ProbeHypsL.toDeco`, when the
oracle value at every strip coupon is the strip value (`stripVal`) of a node of the decorated program and a second
reference, the node carrying the travelling word of the coupon (`hQs`), and the output selected word of every strip
node read at the lifts from an input selected word carries at its two ends the far selections of the first
node of its oracle value under the far member moved by the top label of the child, and the dual selections of that node
under the member of the second reference (`hsel`). -/
theorem ProbeHypsL.toDecoSplit {code : R.Perms ↪ Fin d} {act : H → R.Perms → R.Perms}
    {inProgram outP : CExpr R₀.signature → H}
    {hr : ∀ a, R.readerCount a ≤ d} {hrL : ∀ a, readers a ≤ d} {ws : WordProgram} {wp : CExpr R₀.signature → List ℕ}
    {PD : DecoProgram} {D : DecoReading R} {lift : Fin R₀.letters → H}
    {mv : R.Perms → H → List (Σ a : Fin R₀.letters, Fin (readers a)) → List (Σ a : Fin R₀.letters, Fin (readers a))}
    {AL : LiftSelAlg R₀.letters readers R.Perms H mv} {P : ProbeTables M hsize Λ val}
    {isLocal isLeafP : CExpr R₀.signature → Bool} {stripL : ℕ → Bool}
    {LH : CExpr R₀.signature → List (Fin d) → ℕ → H → R.Perms → H → P.LEntry}
    {PH : CExpr R₀.signature → List (Fin d) → ℕ → H → R.Perms → H → AL.Sel → Fin M.blocks → P.Entry}
    {X : CompressedExpansion R₀.signature} {O : ℕ → (decoAlg PD D).Sel}
    {Q : CExpr R₀.signature → (decoAlg PD D).Sel → Prop} {K : ℕ}
    {Cons : H → ∀ {u v : List (Fin R₀.letters)} (e : Expr R₀.signature u v), Expr.Labels R.Perms readers e → Prop}
    {outSelL : H → ∀ {u v : List (Fin R₀.letters)} (e : Expr R₀.signature u v), Expr.Labels R.Perms readers e →
      List (Σ a : Fin R₀.letters, Fin (readers a)) → List (Σ a : Fin R₀.letters, Fin (readers a))}
    {ty : List (Fin R₀.letters) → H → List (Fin R.letters)}
    {tySel : List (Σ a : Fin R₀.letters, Fin (readers a)) → H → SelWord R}
    {prowL : H → ∀ {u v : List (Fin R₀.letters)} (e : Expr R₀.signature u v), Expr.Labels R.Perms readers e →
      R.Perms → H → ∀ tv : List (Σ a : Fin R₀.letters, Fin (readers a)), tv.map Sigma.fst = v → Fin M.blocks → M.PRow}
    {lmatL : H → ∀ {u v : List (Fin R₀.letters)} (e : Expr R₀.signature u v), Expr.Labels R.Perms readers e →
      R.Perms → H → M.LMat}
    {far dualL : Fin R₀.letters → Fin R₀.letters}
    {nextPort : Fin R₀.letters → List (Fin R₀.letters) → List (Fin R₀.letters)}
    {stripOf : ℕ → Word → Word → Option (List (Fin R₀.letters))}
    {gateEL : Fin R₀.letters → List (Fin R₀.letters) → H → R.Perms → H → P.LEntry}
    {idEL : (Σ a : Fin R₀.letters, Fin (readers a)) → R.Perms → H → H → Fin M.blocks → P.Entry}
    {idLEL : List (Fin R₀.letters) → H → R.Perms → H → P.LEntry} {wl : Letter → Fin R₀.letters}
    {sF sD : (Σ a : Fin R.letters, Fin (R.readerCount a)) → (Σ b : Fin R₀.letters, Fin (readers b))}
    {refL : ℕ → Bool → H}
    (HL : ProbeHypsL code hr hrL outP ws wp (decoAlg PD D) lift AL P isLocal (isStripC stripL) isLeafP LH
      (stripSHL code act inProgram outP ws X AL P lift far dualL nextPort stripOf gateEL idEL idLEL) PH X O Q K Cons outSelL
      ty tySel prowL lmatL)
    (hQs : ∀ l s t σ, stripL l = true → Q (.table l s t) σ → ∃ (j j' : ℕ) (b b' : Bool) (g g' : R.Perms),
      σ = stripVal (PD.len j) j g b j' g' b' ∧
        stripOf l (portWordAt ws s) (portWordAt ws t) = some (stripWord PD wl j b))
    (portOK : List (Fin R₀.letters) → List (Fin R₀.letters) → Prop)
    (hport : ∀ a W Q', portOK (a :: W) Q' → portOK W (nextPort a Q') ∧ (nextPort a Q').length = Q'.length)
    (gate : ∀ (a : Fin R₀.letters) (Q' : List (Fin R₀.letters)),
      Expr R₀.signature Q' ([far a] ++ (nextPort a Q' ++ [dualL a])))
    (hX : ∀ l us vs e, stripL l = true → X.table l us vs = some e → ∃ W, stripOf l us vs = some W ∧
      ∃ hv : W.map far ++ (innerPort nextPort W (us.map X.letterOf) ++ (W.map dualL).reverse) = vs.map X.letterOf,
        e = castTarget hv (readFold far dualL nextPort gate W (us.map X.letterOf)))
    (hportX : ∀ l us vs e W, stripL l = true → X.table l us vs = some e → stripOf l us vs = some W →
      portOK W (us.map X.letterOf))
    (houtP : ∀ (c : CExpr R₀.signature) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
      CExpr.expandVars X ws c = some (E, ps) → outP c = wordPerm lift E.2.1)
    (hsel : ∀ (l : ℕ) (s₀ t a₁ a₂ : ℕ × Bool) (C : CExpr R₀.signature), stripL l = true →
      StripWords ws (.comp (.table l s₀ t) (.tensor (.identity a₁) (.tensor C (.identity a₂)))) →
      ∀ {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
      CExpr.expandVars X ws (.comp (.table l s₀ t) (.tensor (.identity a₁) (.tensor C (.identity a₂)))) =
        some (E, ps) →
      ∀ (ρ : H) (ℓ : Expr.Labels R.Perms readers E.2.2) (y : List (Fin d)) (off : ℕ), Cons ρ E.2.2 ℓ →
      Agrees code hrL E.2.2 ℓ ps y →
      OracleFits wp (decoAlg PD D) O Q (.comp (.table l s₀ t) (.tensor (.identity a₁) (.tensor C (.identity a₂))))
        off →
      Agrees code hrL E.2.2 ℓ (wordCoords ws X wp (.comp (.table l s₀ t) (.tensor (.identity a₁)
        (.tensor C (.identity a₂)))))
        (oracleTurns hr (decoAlg PD D) O (.comp (.table l s₀ t) (.tensor (.identity a₁) (.tensor C (.identity a₂))))
          off) →
      ∀ (h : R.Perms) (su : List (Σ a : Fin R₀.letters, Fin (readers a))), su.map Sigma.fst = E.1 →
      ∀ (j j' : ℕ) (b b' : Bool) (g g' : R.Perms), O off = stripVal (PD.len j) j g b j' g' b' →
      (outSelL ρ E.2.2 ℓ (mv h (leftLift lift E.1 ρ) su)).take (PD.len j) = stripFar PD D sF j b
        (act ((refL j b)⁻¹ * permLift (outP (.comp (.table l s₀ t) (.tensor (.identity a₁)
          (.tensor C (.identity a₂))))) ρ)
          (topCL code act inProgram outP C (((y.drop (nVars (S := R₀.signature) (.table l s₀ t))).drop
            (nVars (S := R₀.signature) (.identity a₁))).take (nVars C)) (permLift (outP (.identity a₂)) ρ)) * g) ∧
      ((outSelL ρ E.2.2 ℓ (mv h (leftLift lift E.1 ρ) su)).drop
        ((outSelL ρ E.2.2 ℓ (mv h (leftLift lift E.1 ρ) su)).length - PD.len j)).reverse = stripDual PD D sD j b g') :
    ProbeHypsL code hr hrL outP ws wp (decoAlg PD D) lift AL P isLocal (isStripC stripL) isLeafP LH
      (stripSHDL code act inProgram outP ws X AL P PD D O lift far dualL nextPort wl sF sD refL gateEL idEL idLEL) PH X O Q K
      Cons outSelL ty tySel prowL lmatL where
  wordBound := HL.wordBound
  localOut := HL.localOut
  localRep := HL.localRep
  leafRep := HL.leafRep
  stripRep := by
    intro f i₁ C i₂ hloc hst hsw E ps hE hK ρ ℓ y off hc hy hfit hw h s sv svw hsv ev hl su hsu hgh col xC hxC
    cases f with
    | table l s₀ t =>
      cases i₁ with
      | identity a₁ =>
        cases i₂ with
        | identity a₂ =>
          have hl₀ : stripL l = true := hst
          obtain ⟨j, j', b, b', g, g', hOv, hW⟩ := hQs l s₀ t (O off) hl₀ hfit.1.2
          by_cases hj0 : PD.len j = 0
          · have hO : O off = .cat (.lit []) (.cat (.ref j g b) (.cat (.ref j' g' b') (.lit []))) := by
              rw [hOv, stripVal, ite_eq_left hj0]
            rw [stripSHDL_eq_empty code act inProgram outP ws X AL P PD D O lift far dualL nextPort wl sF sD refL stripOf
              gateEL idEL idLEL l s₀ t (.identity a₁) C (.identity a₂) y off ρ h s sv col xC j j' b b' g g' [] [] hO hj0
              hW]
            exact HL.stripRep _ _ C _ hloc hst hsw hE hK ρ ℓ y off hc hy hfit hw h s sv svw hsv ev hl su hsu hgh col
              xC hxC
          have hO : O off = .cat (.cat (.ref j g b) (.lit [])) (.cat (.ref j' g' b') (.lit [])) := by
            rw [hOv, stripVal, ite_eq_right hj0]
          obtain ⟨W, vC, eC, psC, hSW, hC, -, -, hA₂, -, -, rfl⟩ :=
            stripNode_facts portOK hport far dualL gate stripL hX hportX hl₀ hsw hE
          have hWj : W = stripWord PD wl j b := Option.some.inj (hSW.symm.trans hW)
          subst hWj
          obtain ⟨hF, hD⟩ := hsel l s₀ t a₁ a₂ C hl₀ hsw hE ρ ℓ y off hc hy hfit hw h su hsu j j' b b' g g' hOv
          rw [← hgh] at hF hD
          have hlen : (stripWord PD wl j b).length = PD.len j := length_stripWord j b
          have hlet : svw.map Sigma.fst =
              (stripWord PD wl j b).map far ++ (vC ++ ((stripWord PD wl j b).map dualL).reverse) := ev
          have hsvl : svw.length = PD.len j + (vC.length + PD.len j) := by
            have := congrArg List.length hlet
            simpa [hlen] using this
          have hmid : (((svw.drop (PD.len j)).take (svw.length - PD.len j - PD.len j)).map Sigma.fst) = vC := by
            rw [show svw.length - PD.len j - PD.len j = vC.length by omega, List.map_take, List.map_drop, hlet,
              List.drop_left' (by simp [hlen]), List.take_left' rfl]
          have hoC := houtP C hC
          have hoi : outP (.identity a₂) = wordPerm lift ((portWordAt ws a₂).map X.letterOf) :=
            houtP (.identity a₂) (E := ⟨_, _, Expr.id ((portWordAt ws a₂).map X.letterOf)⟩) (ps := []) rfl
          have hlam : permLift (outP C) (permLift (outP (.identity a₂)) ρ) =
              leftLift lift ((((AL.den sv).drop (PD.len j)).take ((AL.den sv).length - PD.len j - PD.len j)).map
                Sigma.fst) (leftLift lift ((stripWord PD wl j b).map dualL).reverse ρ) := by
            rw [hsv, hmid, hoC, hoi, hA₂]
            rfl
          rw [stripSHDL_eq_split code act inProgram outP ws X AL P PD D O lift far dualL nextPort wl sF sD refL stripOf gateEL
            idEL idLEL l s₀ t (.identity a₁) C (.identity a₂) y off ρ h s sv col xC j j' b b' g g' [] [] hO hW
            (by rw [hsv]; exact hF)
            (by rw [hsv]; exact hD) hlam]
          exact HL.stripRep _ _ C _ hloc hst hsw hE hK ρ ℓ y off hc hy hfit hw h s sv svw hsv ev hl su hsu hgh col xC
            hxC
        | _ => simp [isStripC] at hst
      | _ => simp [isStripC] at hst
    | _ => simp [isStripC] at hst
  bank := HL.bank

end DecoHandleL

/-! ## The statements at one lift -/

section OneLift

open SymPlGH.Record.Direct (CExpr CompressedExpansion OExpr)

variable {d : ℕ} {ML : MultLines M hsize} {code : R.Perms ↪ Fin d} {hr : ∀ a, R.readerCount a ≤ d}
  {ws : SymPlGH.Record.Direct.WordProgram} {wp : CExpr R.signature → List ℕ} {A : SelAlg R}
  {P : ProbeTables M hsize Λ val} {isLocal isStripP isLeafP : CExpr R.signature → Bool}
  {LH : CExpr R.signature → List (Fin d) → ℕ → R.Perms → P.LEntry}
  {SH : CExpr R.signature → CExpr R.signature → CExpr R.signature → CExpr R.signature → List (Fin d) → ℕ →
    R.Perms → A.Sel → Fin M.blocks → (Fin M.blocks → P.Entry) → P.Entry}
  {PH : CExpr R.signature → List (Fin d) → ℕ → R.Perms → A.Sel → Fin M.blocks → P.Entry}
  {X : CompressedExpansion R.signature} {O : ℕ → A.Sel} {Q : CExpr R.signature → A.Sel → Prop} {K : ℕ}
  {couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R}

end OneLift

section StripEq

open SymPlGH.Record.Direct (CExpr CompressedExpansion)

variable {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] {readers : Fin n → ℕ}
  {d : ℕ} {code : R.Perms ↪ Fin d} {hr : ∀ a, R.readerCount a ≤ d} {hrL : ∀ a, readers a ≤ d}
  {outP : CExpr S → H} {ws : SymPlGH.Record.Direct.WordProgram} {wp : CExpr S → List ℕ} {A : SelAlg R}
  {lift : Fin n → H}
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))}
  {AL : LiftSelAlg n readers R.Perms H mv} {P : ProbeTables M hsize Λ val}
  {isLocal isStripP isLeafP : CExpr S → Bool} {LH : CExpr S → List (Fin d) → ℕ → H → R.Perms → H → P.LEntry}
  {SH SH' : CExpr S → CExpr S → CExpr S → CExpr S → List (Fin d) → ℕ → H → R.Perms → H → AL.Sel → Fin M.blocks →
    (Fin M.blocks → P.Entry) → P.Entry}
  {PH : CExpr S → List (Fin d) → ℕ → H → R.Perms → H → AL.Sel → Fin M.blocks → P.Entry}
  {X : CompressedExpansion S} {O : ℕ → A.Sel} {Q : CExpr S → A.Sel → Prop} {K : ℕ}
  {Cons : H → ∀ {u v : List (Fin n)} (e : Expr S u v), Expr.Labels R.Perms readers e → Prop}
  {outSelL : H → ∀ {u v : List (Fin n)} (e : Expr S u v), Expr.Labels R.Perms readers e →
    List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))}
  {ty : List (Fin n) → H → List (Fin R.letters)} {tySel : List (Σ a : Fin n, Fin (readers a)) → H → SelWord R}
  {prowL : H → ∀ {u v : List (Fin n)} (e : Expr S u v), Expr.Labels R.Perms readers e → R.Perms → H →
    ∀ tv : List (Σ a : Fin n, Fin (readers a)), tv.map Sigma.fst = v → Fin M.blocks → M.PRow}
  {lmatL : H → ∀ {u v : List (Fin n)} (e : Expr S u v), Expr.Labels R.Perms readers e → R.Perms → H → M.LMat}

end StripEq

section DecoUnit

open SymPlGH.Record.Direct (CExpr CompressedExpansion portWordAt)

end DecoUnit

end SymPlGH.Evaluation.Odd.Record

module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.QEpsCutAssembly
public import SymPlGH.Evaluation.Ordinary.Record.Strands.WalkSelPrefix
public import SymPlGH.Evaluation.Ordinary.Record.Q.QEpsCellsSplit
public import SymPlGH.Evaluation.Ordinary.Record.Strands.QEpsLegs

/-!
# The sectors of the outputs of `A` read off the configurations are those of their label references

The label references of the wires, and at the blocks of type Q the sector of the tag of a port (Lemmas 17.26 and 17.27).

The sector vector of prescribed sectors puts at every leg of `A` of the output the sector prescribed at its position
(`legOut_secVec`). The sectors read off the configurations (`εCut` of `soCut`) put on every output `A` of a role, at the
label path of the law, the sector `rdOf sa` read off the resolved label reference of the output at its left label:
the tags of the following readers at a guarded role, the unit code at the root, and the first tag at a collected block,
whose line word keeps the label by the law (`tOε_εCut_role`); at a reader its own tag (`tOε_εCut_reader`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp

section Legs

variable {n : ℕ} (xa : Fin n)

/-- **The sector vector of prescribed sectors puts at an output leg the sector prescribed at its position.** -/
theorem legOut_secVec (wo wi : List (Fin n)) (so si : ℕ → Fin 2) (m : ℕ) (hm : m < wo.length) (h : wo[m] = xa) :
    Ribbon.legOut xa wo (Ribbon.epsRaw (secVec xa wo wi so si)) m = so m := by
  have hm' : m < (wo ++ wi).length := by simp; omega
  have h' : (wo ++ wi)[m] = xa := by rw [List.getElem_append_left hm]; exact h
  have htake : (wo ++ wi).take m = wo.take m := List.take_append_of_le_length (by omega)
  have hlt := count_take_lt xa (wo ++ wi) m hm' h'
  rw [htake] at hlt
  unfold Ribbon.legOut Ribbon.epsRaw
  simp only [List.getElem?_eq_getElem hm, h, ↓reduceIte, hlt, ↓reduceDIte]
  unfold secVec
  have hocc : (occPos xa (wo ++ wi) ⟨(wo.take m).count xa, hlt⟩ : ℕ) = m := by
    have e : (⟨(wo.take m).count xa, hlt⟩ : Fin ((wo ++ wi).count xa)) =
        ⟨((wo ++ wi).take m).count xa, count_take_lt xa (wo ++ wi) m hm' h'⟩ := Fin.ext (by simp [htake])
    rw [e]
    exact occPos_count_take xa (wo ++ wi) m hm' h'
  simp only [hocc, hm, ↓reduceIte]

end Legs

end SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open SymPlGH.Evaluation.Odd.Record Strand LabelProp

section OutLabs

variable {N : ℕ} {W : Type} {Lp : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables Lp}
  (ρ : CompiledRoles T N W) (roleOf : Fin T.signature.coupons → CompiledRole N W)
  (hinj : ∀ k, roleOf (ρ.coupon k) = k) {D : ℕ} [NeZero D] {Gl : Type} [_root_.Group Gl] (tS : Fin D → Gl)
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction Gl J₀] (lineR : LineLetter N → Gl)
  (sa : Fin D → J₀ → Fin 2) (blkSec : W → Config D → J₀ → J₀ → Fin 2)

/-- **The sector read off a resolved label reference** at a label: the sector `sa` of its tag on `A` when it is read
by a tag, zero at a code and off `A`. -/
def rdOf : Fin T.letters → LabVal D (1 + 2 * N) → J₀ → Fin 2 :=
  fun x v l => if x = ρ.letter .even ∧ v.1 = false then sa v.2.1 l else 0

/-- The sector read off at letters other than the strand vanishes. -/
theorem rdOf_ne (x : Fin T.letters) (v : LabVal D (1 + 2 * N)) (l : J₀) (hx : x ≠ ρ.letter .even) :
    rdOf ρ sa x v l = 0 := by
  simp [rdOf, hx]

/-- If the letter at output position `m` of a role coupon is the strand letter, the role output has
    the strand letter at `m`. -/
theorem output_getElem?_even {k : CompiledRole N W} {m : ℕ}
    (hm : m < ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k))).length)
    (h : ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k)))[m] = ρ.letter .even) :
    (k.output ρ.words)[m]? = some .even := by
  have hw : (withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k)) = (k.output ρ.words).map ρ.letter :=
    (withReaders_output_coupon _ _).trans (ρ.output_eq k)
  have h2 : ((k.output ρ.words).map ρ.letter)[m]? = some (ρ.letter .even) := by
    rw [← hw, List.getElem?_eq_getElem hm, h]
  rw [List.getElem?_map] at h2
  obtain ⟨x, hx, hxe⟩ := Option.map_eq_some_iff.mp h2
  rw [hx, ρ.letter_injective hxe]

/-- The word labels of a word starting with lines. -/
theorem wordLabs_lines (ts : List TagRef) : ∀ (ℓs : List (LineLetter N)) (rest : List (CompiledLetter N)),
    wordLabs ts (ℓs.map CompiledLetter.ofLine ++ rest) =
      (ℓs.map (fun ℓ => codeLab (lineTrCode ℓ)) ++ (wordLabs ts rest).1, (wordLabs ts rest).2)
  | [], _ => rfl
  | ℓ :: ℓs, rest => by
    simp only [List.map_cons, List.cons_append, CompiledLetter.ofLine]
    rw [wordLabs, wordLabs_lines ts ℓs rest]

include hinj in
/-- **The sectors read off the configurations at the outputs `A` of a role are those of their label references**: at
the label path of the law, the sector `soCut` at an output `A` is `rdOf sa` at the resolved label reference of the
output and its left label, when a collected block carries the sector of its first tag (`hblk`). -/
theorem tOε_εCut_role (hblk : ∀ w τ b c, blkSec w τ b c = sa τ.1 b)
    (si : Fin (withReaders T.signature).coupons → Config D → J₀ → J₀ → ℕ → Fin 2)
    (zz : List (Fin D) × List (Fin D)) (k : CompiledRole N W) (refs : TagRefs)
    (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k))))
    (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k))))
    (hq : fibreLawP lineR tS ρ roleOf zz (Fin.castAdd T.letters (ρ.coupon k), refs) p = some q) (m : ℕ)
    (hm : m < ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k))).length)
    (hA : ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k)))[m] = ρ.letter .even) :
    tOε ρ (Fin.castAdd T.letters (ρ.coupon k), refs)
        (CutGaugeQ.εCut ρ (soCut sa (fun v l => tS v • l) (fun _ _ _ => 0) (fun τ b _ => sa τ.1 b) blkSec roleOf) si
          (Fin.castAdd T.letters (ρ.coupon k)) (refConfig zz refs) (p 0) (p (Fin.last _))) m =
      rdOf ρ sa (ρ.letter .even) (((outLabs ρ.words k refs).map (refLab zz)).getD m labDflt)
        (wiresLabel tS (codeTrOf lineR) (p 0) (((outLabs ρ.words k refs).map (refLab zz)).take m)) := by
  have hk := output_getElem?_even ρ hm hA
  unfold tOε CutGaugeQ.εCut
  rw [legOut_secVec _ _ _ _ _ m hm hA]
  simp only [soCut, Fin.addCases_left, hinj]
  cases k with
  | root =>
    rcases m with _ | m <;> simp [CompiledRole.output] at hk
    simp [roleSo, rdOf, outLabs, wordLabs, roleTagRefsP, isGuardedRole, keepsTag, CompiledRole.input,
      CompiledRole.output, codeLab, refLab]
  | copy =>
    rcases m with _ | _ | m <;> simp [CompiledRole.output] at hk
    · simp [roleSo, rdOf, outLabs, wordLabs, roleTagRefsP, isGuardedRole, CompiledRole.input,
        CompiledRole.output, tagLab, refLab, refConfig]
    · simp [roleSo, rdOf, outLabs, wordLabs, roleTagRefsP, isGuardedRole, CompiledRole.input,
        CompiledRole.output, tagLab, refLab, refConfig, labStep, labTr]
  | split o =>
    rcases m with _ | _ | m <;> simp [CompiledRole.output] at hk
    simp [roleSo, rdOf, outLabs, wordLabs, roleTagRefsP, isGuardedRole, CompiledRole.input,
      CompiledRole.output, tagLab, refLab, refConfig, labStep, labTr]
  | evenField r =>
    rcases m with _ | m <;> simp [CompiledRole.output] at hk
    simp [roleSo, rdOf, outLabs, wordLabs, roleTagRefsP, isGuardedRole, CompiledRole.input,
      CompiledRole.output, tagLab, refLab, refConfig]
  | block w =>
    have hml : m = (ρ.words w).length := by
      simp only [CompiledRole.output] at hk
      rcases lt_trichotomy m (ρ.words w).length with h | h | h
      · rw [List.getElem?_append_left (by simpa using h), List.getElem?_map, List.getElem?_eq_getElem h] at hk
        simp [CompiledLetter.ofLine] at hk
      · exact h
      · rw [List.getElem?_append_right (l₁ := (ρ.words w).map CompiledLetter.ofLine) (by simp; omega)] at hk
        obtain ⟨h1, -⟩ := List.getElem?_eq_some_iff.mp hk
        simp only [List.length_map, List.length_singleton] at h1
        omega
    subst hml
    have hout : outLabs ρ.words (.block w) refs =
        (ρ.words w).map (fun ℓ => codeLab (lineTrCode ℓ)) ++ [tagLab refs.1] := by
      simp only [outLabs, CompiledRole.output, roleTagRefsP, isGuardedRole, keepsTag, CompiledRole.input]
      rw [wordLabs_lines]
      rfl
    have hq' := fibreLawP_out_role ρ roleOf lineR tS hinj zz (.block w) refs _ p q rfl hq
    have hends := fibreLawP_keeps_ends lineR tS ρ roleOf zz _ _ _ hq
    obtain ⟨-, -, hin, -⟩ := fibreLawP_adm lineR tS ρ roleOf zz hq
    rw [atomCsP_coupon, hinj] at hin
    have hil : ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.block w)))).length = 1 := by
      rw [withReaders_input_coupon, ρ.input_eq]; rfl
    have hp1 : p (Fin.last _) = tS (refConfig zz refs).1 • p 0 := by
      simp only [roleCsP, roleTagsP, isGuardedRole, keepsTag, CompiledRole.input, wordCs, StepsOK] at hin
      have h1 := hin.1 _ rfl
      have e1 : lab p 1 = p (Fin.last _) := by
        unfold lab
        split_ifs with hh
        · congr 1; ext; show 1 = _; rw [Fin.val_last, hil]
        · exact absurd (by rw [hil]; omega) hh
      have e0 : lab p 0 = p 0 := by
        unfold lab
        split_ifs with hh
        · rfl
        · exact absurd (by omega) hh
      rw [← e1, h1, e0]
    have hol : ((outLabs ρ.words (.block w) refs).map (refLab zz)).length =
        ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.block w)))).length := by
      rw [withReaders_output_coupon, ρ.output_eq, List.length_map, List.length_map, outLabs_length]
    have hql := hends.2
    rw [hq', wiresPath_last_eq tS (codeTrOf lineR) _ _ hol, hp1, hout, List.map_append, wiresLabel_append] at hql
    have hb' : wiresLabel tS (codeTrOf lineR) (p 0)
        (((ρ.words w).map (fun ℓ => codeLab (lineTrCode ℓ))).map (refLab zz)) = p 0 := by
      simp only [List.map_cons, List.map_nil, wiresLabel_cons, wiresLabel_nil] at hql
      have : labStep tS (codeTrOf lineR) (refLab zz (tagLab refs.1 : LabRef (1 + 2 * N))) = tS (refConfig zz refs).1 :=
        by simp [labStep, labTr, refLab, tagLab, refConfig]
      rw [this] at hql
      exact smul_left_cancel _ hql
    have hlen : (ρ.words w).length = (((ρ.words w).map (fun ℓ => codeLab (lineTrCode ℓ))).map (refLab zz)).length := by
      simp
    rw [hout, List.map_append, hlen, List.take_left, List.getD_append_right _ _ _ _ (le_refl _), Nat.sub_self, hb']
    simp [roleSo, hblk, rdOf, refLab, tagLab, refConfig]
  | _ => all_goals (rcases m with _ | _ | m <;> simp [CompiledRole.output, CompiledLetter.ofLine] at hk)

/-- **The sector read off the configuration at the output of a reader is that of its own tag** at its left label. -/
theorem tOε_εCut_reader (si : Fin (withReaders T.signature).coupons → Config D → J₀ → J₀ → ℕ → Fin 2)
    (zz : List (Fin D) × List (Fin D)) (x : Fin T.letters) (r : ℕ)
    (p : Path J₀ ((withReaders T.signature).input (Fin.natAdd T.signature.coupons x))) (m : ℕ)
    (hm : m < ((withReaders T.signature).output (Fin.natAdd T.signature.coupons x)).length)
    (hA : ((withReaders T.signature).output (Fin.natAdd T.signature.coupons x))[m] = ρ.letter .even) :
    tOε ρ (Fin.natAdd T.signature.coupons x, readerRefs r)
        (CutGaugeQ.εCut ρ (soCut sa (fun v l => tS v • l) (fun _ _ _ => 0) (fun τ b _ => sa τ.1 b) blkSec roleOf) si
          (Fin.natAdd T.signature.coupons x) (refConfig zz (readerRefs r)) (p 0) (p (Fin.last _))) m =
      rdOf ρ sa (ρ.letter .even) ([refLab zz (tagLab (false, r) : LabRef (1 + 2 * N))].getD m labDflt)
        (wiresLabel tS (codeTrOf lineR) (p 0) ([refLab zz (tagLab (false, r) : LabRef (1 + 2 * N))].take m)) := by
  unfold tOε CutGaugeQ.εCut
  rw [legOut_secVec _ _ _ _ _ m hm hA]
  have hm1 : m = 0 := by rw [withReaders_output_reader] at hm; simpa using hm
  subst hm1
  simp only [soCut, Fin.addCases_right]
  simp [rdOf, refLab, tagLab, refConfig, readerRefs]

end OutLabs

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord

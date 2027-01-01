module

public import SymPlGH.Paper.Section14PlusDiscFamilyWrapBand
public import SymPlGH.Paper.Section14RecordPlusExpand

/-!
# Both ends of a nested cup carry the same letter (Lemma 14.36)

The first wire passes two identity leaves. The inner cup begins two leaves later,
and its two endpoints retain their order inside the outer pair.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} (Cat : PlusCatalogue P) (ws W : WordProgram)

private theorem bandCup_flipLen (W : WordProgram) (p : ℕ × Bool) :
    (portWordAt W (p.1, !p.2)).length = (portWordAt W p).length := by
  cases p with | mk q b => cases b <;> simp [portWordAt, WordNode.dualWord]

theorem bandCup_free : ∀ ps : List (ℕ × Bool), OccFree (Cat.cupPorts ws ps) = true
  | [] => rfl
  | [_] => rfl
  | _ :: q :: qs => by simp [PlusCatalogue.cupPorts, OccFree, bandCup_free (q :: qs)]

theorem bandCup_src_cons (p : ℕ × Bool) (ps : List (ℕ × Bool)) (o : ℕ) :
    runSrc W (Cat.cupPorts ws (p :: ps)) o = [] := by
  cases ps <;> rfl

theorem bandCup_src (ps : List (ℕ × Bool)) (o : ℕ)
    (h0 : (portWordAt W (Cat.emptyAddr ws,false)).length = 0) :
    runSrc W (Cat.cupPorts ws ps) o = [] := by
  cases ps with
  | nil => simp [PlusCatalogue.cupPorts, runSrc, lettersAt, h0]
  | cons p ps => exact bandCup_src_cons Cat ws W p ps o

theorem bandCup_length_cons : ∀ (p : ℕ × Bool) (ps : List (ℕ × Bool)) (o : ℕ),
    (∀ a ∈ p :: ps, (portWordAt W a).length = 1) →
    (runTgt W (Cat.cupPorts ws (p :: ps)) o).length = 2 * (p :: ps).length
  | p, [], o, hp => by simp [PlusCatalogue.cupPorts, runTgt, lettersAt, hp p (by simp)]
  | p, q :: qs, o, hp => by
    have hu := hp p (by simp)
    have hi := bandCup_length_cons q qs (o+1+1) (fun a ha => hp a (List.mem_cons_of_mem _ ha))
    rw [PlusCatalogue.cupPorts]
    case x_1 => simp
    simp only [runTgt, leafCount, List.length_append, hi, lettersAt, List.length_map, List.length_range,
      bandCup_flipLen, hu, List.length_cons]
    omega

theorem bandCup_length (ps : List (ℕ × Bool)) (o : ℕ)
    (h0 : (portWordAt W (Cat.emptyAddr ws,false)).length = 0)
    (hp : ∀ a ∈ ps, (portWordAt W a).length = 1) :
    (runTgt W (Cat.cupPorts ws ps) o).length = 2 * ps.length := by
  cases ps with
  | nil => simp [PlusCatalogue.cupPorts, runTgt, lettersAt, h0]
  | cons p ps => exact bandCup_length_cons Cat ws W p ps o hp

variable {Cat ws W} {RT : RecordDatum P.L} {H : Type} [Group H]
  {T : LiftedLetters RT P.R.letters H} {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {inProgram outP : CExpr P.R.signature → H} {X : CompressedExpansion P.R.signature}
  {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} {ρ : H} {c : CExpr P.R.signature} {y : List (Fin d)}
  {l : H} {o vb : ℕ}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐰" => WireMove T code act inProgram outP X W passes ρ c y
local notation "𝐛" => WireBands T code act inProgram outP X W passes ρ c y

/-- A cup of single letters has a path carrying the identity to each of the two
occurrences of its i-th letter, at the two mirror positions of the target. -/
theorem WireBands.bandCup {ps : List (ℕ × Bool)} (h : 𝐛 l (Cat.cupPorts ws ps) o vb)
    (hact : ∀ t, act t 1 = 1) (hp : ∀ p ∈ ps, (portWordAt W p).length = 1)
    (i : ℕ) (hi : i < ps.length) :
    ∃ a b, ((runTgt W (Cat.cupPorts ws ps) o).map Prod.fst)[i]? = some a ∧
      ((runTgt W (Cat.cupPorts ws ps) o).map Prod.fst)[ps.length + (ps.length - 1 - i)]? = some b ∧
      𝐰 (o + 2 * i, 0) a 1 ∧ 𝐰 (o + 2 * i, 0) b 1 := by
  induction ps generalizing l o vb i with
  | nil => simp at hi
  | cons p ps ih =>
    have hu := hp p (by simp)
    cases ps with
    | nil =>
      have : i = 0 := by simpa using hi
      subst i
      refine ⟨(o,0), (o,0), ?_, ?_, WireMove.refl _, WireMove.refl _⟩ <;>
        simp [PlusCatalogue.cupPorts, runTgt, lettersAt, hu]
    | cons q qs =>
      have hv := (bandCup_flipLen W p).trans hu
      have hp' : ∀ a ∈ q::qs, (portWordAt W a).length = 1 :=
        fun a ha => hp a (List.mem_cons_of_mem _ ha)
      let b := Cat.cupPorts ws (q::qs)
      let t := (runTgt W b (o + 1 + 1)).map Prod.fst
      have hlen : t.length = 2 * (q :: qs).length := by
        rw [show t.length = (runTgt W b (o + 1 + 1)).length from List.length_map _]
        exact bandCup_length_cons Cat ws W q qs _ hp'
      have ht : (runTgt W (Cat.cupPorts ws (p::q::qs)) o).map Prod.fst =
          (o+1,0) :: (t ++ [(o+1+1+leafCount b,0)]) := by
        rw [PlusCatalogue.cupPorts]
        case x_1 => simp
        simp [runTgt, leafCount, hu, hv, lettersAt, t, b]
      rw [PlusCatalogue.cupPorts] at h
      case x_1 => simp
      simp only [ht]
      cases i with
      | zero =>
        have hfree : OccFree (CExpr.tensor (.identity p)
            (.tensor b (.identity (p.1, !p.2)))) = true := by
          simp [OccFree, b, bandCup_free Cat ws]
        have hs := bandCup_src_cons Cat ws W q qs
        refine ⟨(o+1,0), (o+1+1+leafCount b,0), rfl, ?_, ?_, ?_⟩
        · have e : (p :: q :: qs).length + ((p :: q :: qs).length - 1 - 0) = t.length + 1 := by
            simp only [List.length_cons] at hlen ⊢
            omega
          rw [e, List.getElem?_cons_succ, List.getElem?_append_right le_rfl, Nat.sub_self]
          rfl
        · apply h.free hact hfree (k := 0) <;> simp [runTgt, runSrc, lettersAt, hu, leafCount]
        · apply h.free hact hfree (k := 1) <;> simp [runTgt, runSrc, lettersAt, hu, hv, leafCount, b, hs]
      | succ i =>
        have hi' : i < (q :: qs).length := Nat.lt_of_succ_lt_succ hi
        obtain ⟨a,a',ha,ha',hm,hm'⟩ := ih h.comp_right.tensor_right.tensor_left hp' i hi'
        have e : (p::q::qs).length + ((p::q::qs).length - 1 - (i+1)) =
            ((q::qs).length + ((q::qs).length - 1 - i)) + 1 := by
          simp only [List.length_cons]
          omega
        refine ⟨a,a',?_,?_,?_,?_⟩
        · rw [List.getElem?_cons_succ, List.getElem?_append_left (by omega)]
          exact ha
        · rw [e, List.getElem?_cons_succ, List.getElem?_append_left (by omega)]
          exact ha'
        · rw [show o + 2 * (i+1) = o + 1 + 1 + 2 * i by omega]
          exact hm
        · rw [show o + 2 * (i+1) = o + 1 + 1 + 2 * i by omega]
          exact hm'


end SymPlGH.Paper.Section14Record

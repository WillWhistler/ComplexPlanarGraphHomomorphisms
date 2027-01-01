module

public import SymPlGH.Paper.Section14PlusDiscFamilyWrapCupPosIds
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandStripSegments

/-!
# The two wire paths to a cap in a nested string of caps (Lemma 14.36)

The cap of the first port is between two identities on the remaining ports. A
later pair of wires passes through those identities before entering the tail.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

/-- The first stage of the cap on a non-singleton word of ports. -/
def capSlotHead (p : ℕ × Bool) (qs : List (ℕ × Bool)) : CExpr P.R.signature :=
  .tensor (Cat.idPorts ws (dualPorts qs)) (.tensor (.cap p) (Cat.idPorts ws qs))

/-- The offset of the cap of port i from the first leaf of the nested caps. -/
def capSlotBase : List (ℕ × Bool) → ℕ → ℕ
  | [], _ => 0
  | [_], _ => 0
  | _ :: q :: qs, 0 => leafCount (Cat.idPorts ws (dualPorts (q :: qs)))
  | p :: q :: qs, i+1 => leafCount (capSlotHead Cat ws p (q :: qs)) + capSlotBase (q :: qs) i

theorem capSlotHead_eq (p q : ℕ × Bool) (qs : List (ℕ × Bool)) :
    Cat.capPorts ws (p::q::qs) = .comp (capSlotHead Cat ws p (q::qs)) (Cat.capPorts ws (q::qs)) := rfl

theorem capSlotHead_vars (p : ℕ × Bool) (qs : List (ℕ × Bool)) :
    nVars (capSlotHead Cat ws p qs) = 0 := by
  simp [nVars, capSlotHead, CExpr.varKinds]

section Lift

variable {H : Type} [Group H]

/-- The right lift of the i-th cap. Only the identity on the remaining ports
is tensored to its right, and the last cap stands alone. -/
def capSlotLift (outP : CExpr P.R.signature → H) (l : H) (ps : List (ℕ × Bool)) (i : ℕ) : H :=
  if ps.drop (i + 1) = [] then l else permLift (outP (Cat.idPorts ws (ps.drop (i + 1)))) l

variable {Cat ws} {outP : CExpr P.R.signature → H} {ρ l : H} {c : CExpr P.R.signature} {o j vb : ℕ}

theorem PosAtL.bandCap {ps : List (ℕ × Bool)}
    (h : PosAtL outP ρ c (Cat.capPorts ws ps) o j vb l) (i : ℕ) (hi : i < ps.length) :
    ∃ j', PosAtL outP ρ c (.cap ps[i]) (o + capSlotBase Cat ws ps i) j' vb (capSlotLift Cat ws outP l ps i) := by
  induction ps generalizing o j vb i with
  | nil => simp at hi
  | cons p ps ih =>
    cases ps with
    | nil =>
      have : i = 0 := by simpa using hi
      subst i
      exact ⟨j,h⟩
    | cons q qs =>
      rw [capSlotHead_eq] at h
      cases i with
      | zero =>
        have h' := h.compL
        unfold capSlotHead at h'
        have h'' := h'.tens_r.tens_l
        have hz : nVars (Cat.idPorts ws (dualPorts (q::qs))) = 0 := by simp [nVars]
        rw [hz, Nat.add_zero] at h''
        exact ⟨_,h''⟩
      | succ i =>
        have h' := h.compR
        rw [capSlotHead_vars, Nat.add_zero] at h'
        obtain ⟨j',hj'⟩ := ih h' i (Nat.lt_of_succ_lt_succ hi)
        refine ⟨j', ?_⟩
        rw [capSlotBase, ← Nat.add_assoc]
        exact hj'

end Lift

private theorem capBand_len : ∀ ps : List (ℕ × Bool),
    (∀ p ∈ ps, (portWordAt (Cat.plusProgram ws) p).length = 1) → railPortsLen Cat ws ps = ps.length
  | [], _ => rfl
  | p::ps, hp => by
    have h := capBand_len ps (fun a ha => hp a (List.mem_cons_of_mem _ ha))
    unfold railPortsLen at h ⊢
    simp only [List.map_cons, List.sum_cons, hp p (by simp), h, List.length_cons]
    omega

private theorem capBand_dual {ps : List (ℕ × Bool)}
    (hp : ∀ p ∈ ps, (portWordAt (Cat.plusProgram ws) p).length = 1) :
    ∀ p ∈ dualPorts ps, (portWordAt (Cat.plusProgram ws) p).length = 1 := by
  intro p h
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
  have ht := hp q (List.mem_reverse.mp hq)
  cases q with
  | mk k b => cases b <;> simpa [portWordAt, WordNode.dualWord] using ht

private theorem capBand_ids {ps : List (ℕ × Bool)}
    (hp : ∀ p ∈ ps, (portWordAt (Cat.plusProgram ws) p).length = 1) (o : ℕ) :
    ((runTgt (Cat.plusProgram ws) (Cat.idPorts ws ps) o).map Prod.fst).length = ps.length := by
  rw [List.length_map, length_runTgt_idPortsR, capBand_len Cat ws ps hp]

variable {Cat ws} {RT : RecordDatum P.L} {H : Type} [Group H]
  {T : LiftedLetters RT P.R.letters H} {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {inProgram outP : CExpr P.R.signature → H} {X : CompressedExpansion P.R.signature}
  {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} {ρ : H} {c : CExpr P.R.signature} {y : List (Fin d)}
  {l : H} {o vb : ℕ}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐖" => Cat.plusProgram ws
local notation "𝐰" => WireMove T code act inProgram outP X (𝐖) passes ρ c y
local notation "𝐛" => WireBands T code act inProgram outP X (𝐖) passes ρ c y

/-- Each of the two mirror slots of a single-letter port has a path to the
corresponding cap carrying the identity permutation. -/
theorem WireBands.bandCap {ps : List (ℕ × Bool)} (h : 𝐛 l (Cat.capPorts ws ps) o vb)
    (hact : ∀ t, act t 1 = 1) (hp : ∀ p ∈ ps, (portWordAt (𝐖) p).length = 1)
    (i : ℕ) (hi : i < ps.length) :
    ∃ a b, ((runSrc (𝐖) (Cat.capPorts ws ps) o).map Prod.fst)[ps.length - 1 - i]? = some a ∧
      ((runSrc (𝐖) (Cat.capPorts ws ps) o).map Prod.fst)[ps.length + i]? = some b ∧
      𝐰 a (o + capSlotBase Cat ws ps i, 0) 1 ∧ 𝐰 b (o + capSlotBase Cat ws ps i, 0) 1 := by
  induction ps generalizing o vb i with
  | nil => simp at hi
  | cons p ps ih =>
    have hu := hp p (by simp)
    cases ps with
    | nil =>
      have : i = 0 := by simpa using hi
      subst i
      refine ⟨(o,0), (o,0), ?_, ?_, WireMove.refl _, WireMove.refl _⟩ <;>
        simp [PlusCatalogue.capPorts, runSrc, lettersAt, hu]
    | cons q qs =>
      have hp' : ∀ a ∈ q::qs, (portWordAt (𝐖) a).length = 1 :=
        fun a ha => hp a (List.mem_cons_of_mem _ ha)
      let L := Cat.idPorts ws (dualPorts (q::qs))
      let R := Cat.idPorts ws (q::qs)
      let z := (o + leafCount L, 0)
      let A := (runTgt (𝐖) L o).map Prod.fst
      let B := (runTgt (𝐖) R (o + leafCount L + 1)).map Prod.fst
      let f := capSlotHead Cat ws p (q::qs)
      have ha : A.length = (q::qs).length := by
        rw [show A.length = (dualPorts (q::qs)).length from
          capBand_ids Cat ws (capBand_dual Cat ws hp') o]
        simp [dualPorts]
      have hb : B.length = (q::qs).length := capBand_ids Cat ws hp' _
      have hs : (runSrc (𝐖) (Cat.capPorts ws (p::q::qs)) o).map Prod.fst =
          A ++ z :: z :: B := by
        rw [capSlotHead_eq]
        simp [capSlotHead, runSrc, rotPos_ends, hu, lettersAt, leafCount, A, L, R, B, z]
      have ht : (runTgt (𝐖) f o).map Prod.fst = A ++ B := by
        simp [f, capSlotHead, runTgt, leafCount, A, L, R, B]
      rw [capSlotHead_eq] at h
      simp only [hs]
      cases i with
      | zero =>
        refine ⟨z,z,?_,?_,WireMove.refl _,WireMove.refl _⟩
        · rw [List.getElem?_append_right (by rw [ha]; simp)]
          simp [ha]
        · rw [List.getElem?_append_right (by rw [ha]; simp)]
          simp [ha]
      | succ i =>
        have hi' : i < (q::qs).length := Nat.lt_of_succ_lt_succ hi
        obtain ⟨a,b,h₁,h₂,ha',hb'⟩ := ih h.comp_right hp' i hi'
        let j := (q::qs).length - 1 - i
        let k := (q::qs).length + i
        have hj : j < A.length := by unfold j; omega
        have hk : k < (A ++ B).length := by unfold k; rw [List.length_append]; omega
        have hj' : j < (A ++ B).length := by rw [List.length_append]; omega
        have ma : 𝐰 (A++B)[j] a 1 := by
          apply h.free hact (rotPos_capFree Cat ws _) _ h₁
          rw [ht]
          exact List.getElem?_eq_getElem hj'
        have mb : 𝐰 (A++B)[k] b 1 := by
          apply h.free hact (rotPos_capFree Cat ws _) _ h₂
          rw [ht]
          exact List.getElem?_eq_getElem hk
        have ej : (p::q::qs).length - 1 - (i+1) = j := by unfold j; simp only [List.length_cons]; omega
        have ek : (p::q::qs).length + (i+1) = k + 2 := by unfold k; simp only [List.length_cons]; omega
        refine ⟨(A++B)[j], (A++B)[k], ?_, ?_, ?_, ?_⟩
        · rw [ej, ← List.getElem?_eq_getElem hj', List.getElem?_append_left hj,
            List.getElem?_append_left hj]
        · have hk₀ : A.length ≤ k := by unfold k; omega
          rw [ek, ← List.getElem?_eq_getElem hk, List.getElem?_append_right (by omega),
            List.getElem?_append_right hk₀, show k + 2 - A.length = k - A.length + 2 by omega,
            List.getElem?_cons_succ, List.getElem?_cons_succ]
        · rw [capSlotBase, ← Nat.add_assoc]
          simpa only [one_mul] using ma.trans ha'
        · rw [capSlotBase, ← Nat.add_assoc]
          simpa only [one_mul] using mb.trans hb'


end SymPlGH.Paper.Section14Record

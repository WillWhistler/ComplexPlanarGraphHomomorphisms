module

public import SymPlGH.Paper.Section14RecordPlusRunsSimWirePaths
public import SymPlGH.Paper.Section14RecordPlusRunsMoveRotExpr

/-!
# The identities after the cup of a rotated node, absorbed

After the cup of the rotated node, the identities on the two halves of its target, `1_Q ⊗ 1_P`, stand before the
middle part `1_Q ⊗ (x ⊗ 1_P)` of the rotation, whose source is the same string when `x` has no source. The layer is
absorbed (`rotAbsorb_sim`): `(1_Q ⊗ 1_P) ; ((1_Q ⊗ (x ⊗ 1_P)) ; Z)` simulates `(1_Q ⊗ (x ⊗ 1_P)) ; Z`, for the runs and
the occurrences, an occurrence of the layer going to the same occurrence of the identities of the middle part.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open Classical

section Absorb

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

/-- The identities on the two halves of the target of the cup of a rotation. -/
abbrev PlusCatalogue.rotIds (Q Pp : List (ℕ × Bool)) : CExpr P.R.signature :=
  .tensor (Cat.idPorts ws Q) (Cat.idPorts ws Pp)

/-- The middle part of a rotated node and the cap after it. -/
abbrev PlusCatalogue.rotRest (Q Pp : List (ℕ × Bool)) (x Z : CExpr P.R.signature) : CExpr P.R.signature :=
  .comp (.tensor (Cat.idPorts ws Q) (.tensor x (Cat.idPorts ws Pp))) Z

/-- An occurrence of the identities on the two halves at its place in the middle part. -/
def rotAbsorbPk (lQ lx : ℕ) (_q : ℕ) (β : OccBlock) : OccBlock := if β.leaf < lQ then β else shiftB lx β

variable {Cat ws}

theorem runSrc_at {n : ℕ} {S : CouponSignature n} {W : WordProgram} (c : CExpr S) (l : ℕ) :
    runSrc W c l = (runSrc W c 0).map (shiftLB l) := by simpa using runSrc_shift W c 0 l

theorem runTgt_at {n : ℕ} {S : CouponSignature n} {W : WordProgram} (c : CExpr S) (l : ℕ) :
    runTgt W c l = (runTgt W c 0).map (shiftLB l) := by simpa using runTgt_shift W c 0 l

variable {Q Pp : List (ℕ × Bool)} {x Z : CExpr P.R.signature}

theorem runSrc_rotRest (hsrcx : runSrc (Cat.plusProgram ws) x 0 = []) :
    runSrc (Cat.plusProgram ws) (Cat.rotRest ws Q Pp x Z) 0 =
      runSrc (Cat.plusProgram ws) (Cat.idPorts ws Q) 0 ++
        (runSrc (Cat.plusProgram ws) (Cat.idPorts ws Pp) 0).map
          (shiftLB (leafCount (Cat.idPorts ws Q) + leafCount x)) := by
  show runSrc _ (Cat.idPorts ws Q) 0 ++ (runSrc _ x (0 + _) ++ runSrc _ (Cat.idPorts ws Pp) (0 + _ + leafCount x)) = _
  rw [runSrc_at x, hsrcx, List.map_nil, List.nil_append, runSrc_at (Cat.idPorts ws Pp)]
  simp

theorem runTgt_rotIds :
    runTgt (Cat.plusProgram ws) (Cat.rotIds ws Q Pp) 0 =
      runTgt (Cat.plusProgram ws) (Cat.idPorts ws Q) 0 ++
        (runTgt (Cat.plusProgram ws) (Cat.idPorts ws Pp) 0).map (shiftLB (leafCount (Cat.idPorts ws Q))) := by
  show runTgt _ _ 0 ++ runTgt _ _ (0 + _) = _
  rw [runTgt_zero_add]

theorem runSrc_rotIds :
    runSrc (Cat.plusProgram ws) (Cat.rotIds ws Q Pp) 0 =
      runSrc (Cat.plusProgram ws) (Cat.idPorts ws Q) 0 ++
        (runSrc (Cat.plusProgram ws) (Cat.idPorts ws Pp) 0).map (shiftLB (leafCount (Cat.idPorts ws Q))) := by
  show runSrc _ _ 0 ++ runSrc _ _ (0 + _) = _
  rw [runSrc_zero_add]

/-- An occurrence letter of an identity of ports stands at a place of its source. -/
theorem idPorts_occ_place {L : List (ℕ × Bool)} {X : ℕ} {β : OccBlock}
    (hβ : OccAt (Cat.plusProgram ws) (Cat.idPorts ws L) X β) {p : ℕ}
    (hp : p < ((Cat.plusProgram ws).word X).length) :
    ∃ (k : ℕ) (a : Bool), (runSrc (Cat.plusProgram ws) (Cat.idPorts ws L) 0)[k]? =
      some (blockLetter (Cat.plusProgram ws) X β p, a) := by
  have hx : OccLetter (Cat.plusProgram ws) (Cat.idPorts ws L) X p (blockLetter (Cat.plusProgram ws) X β p) :=
    (occLetter_iff _ _ _ p _).mpr ⟨hp, β, hβ, rfl⟩
  have hl := (idLike_idPorts (Cat := Cat) (ws := ws) L).letters _ (runLetter_of_occ (Cat.plusProgram ws) X _ p _ hx)
  obtain ⟨k, hk⟩ := List.getElem?_of_mem hl
  obtain ⟨a, ha⟩ := getElem?_map_fst_pair hk
  exact ⟨k, a, ha⟩

theorem getElem?_append_map_shift {l₁ l₂ : List ((ℕ × ℕ) × Bool)} {k : ℕ} {vb : (ℕ × ℕ) × Bool} (L : ℕ)
    (h : l₂[k]? = some vb) : (l₁ ++ l₂.map (shiftLB L))[l₁.length + k]? = some (shiftLB L vb) := by
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_map, h]; rfl

theorem blockLetter_shift_unshift {W : WordProgram} (Q o : ℕ) (β : OccBlock) (h : o ≤ β.leaf) (p : ℕ) :
    shiftL o (blockLetter W Q (unshiftB o β) p) = blockLetter W Q β p := by
  rw [← blockLetter_shift, shiftB_unshiftB h]

theorem getElem?_append_map_cases {l₁ l₂ : List ((ℕ × ℕ) × Bool)} {k : ℕ} {vb : (ℕ × ℕ) × Bool} {L : ℕ}
    (h : (l₁ ++ l₂.map (shiftLB L))[k]? = some vb) :
    (k < l₁.length ∧ l₁[k]? = some vb) ∨
      (l₁.length ≤ k ∧ ∃ vb₀, l₂[k - l₁.length]? = some vb₀ ∧ vb = shiftLB L vb₀) := by
  by_cases hk : k < l₁.length
  · exact .inl ⟨hk, by rwa [List.getElem?_append_left hk] at h⟩
  · right
    refine ⟨not_lt.mp hk, ?_⟩
    rw [List.getElem?_append_right (not_lt.mp hk), List.getElem?_map] at h
    cases h₂ : l₂[k - l₁.length]? with
    | none => rw [h₂] at h; cases h
    | some vb₀ => rw [h₂] at h; exact ⟨vb₀, rfl, (Option.some.inj h).symm⟩

/-- **The identities after the cup of a rotated node are absorbed**, for the runs and the occurrences. -/
theorem rotAbsorb_sim (hsrcx : runSrc (Cat.plusProgram ws) x 0 = [])
    {addr : ℕ → ℕ} {GO GB : ℕ → Prop} :
    RunSim (Cat.plusProgram ws) (.comp (Cat.rotIds ws Q Pp) (Cat.rotRest ws Q Pp x Z)) (Cat.rotRest ws Q Pp x Z)
      (absorbBack (Cat.rotIds ws Q Pp) (Cat.rotRest ws Q Pp x Z) (Cat.plusProgram ws)) (fun _ => False)
      (fun _ => False) ∧
    (∀ N : ℕ × ℕ → Prop, LiftC (W := Cat.plusProgram ws) (.comp (Cat.rotIds ws Q Pp) (Cat.rotRest ws Q Pp x Z))
      (Cat.rotRest ws Q Pp x Z)
      (absorbBack (Cat.rotIds ws Q Pp) (Cat.rotRest ws Q Pp x Z) (Cat.plusProgram ws))
      (fun y => N (absorbBack (Cat.rotIds ws Q Pp) (Cat.rotRest ws Q Pp x Z) (Cat.plusProgram ws) y)) N) ∧
    OccSim (Cat.plusProgram ws) (.comp (Cat.rotIds ws Q Pp) (Cat.rotRest ws Q Pp x Z)) (Cat.rotRest ws Q Pp x Z)
      (absorbBack (Cat.rotIds ws Q Pp) (Cat.rotRest ws Q Pp x Z) (Cat.plusProgram ws)) (fun _ => False)
      (fun _ => False) addr GO GB
      (absorbB (Cat.rotIds ws Q Pp) (rotAbsorbPk (leafCount (Cat.idPorts ws Q)) (leafCount x)))
      (fun _ => shiftB (leafCount (Cat.rotIds ws Q Pp))) := by
  set lQ := leafCount (Cat.idPorts ws Q)
  have hII : IdLike (Cat.plusProgram ws) (Cat.rotIds ws Q Pp) :=
    IdLike.tensor (idLike_idPorts (Cat := Cat) (ws := ws) Q) (idLike_idPorts (Cat := Cat) (ws := ws) Pp)
  have hIs : runSrc (Cat.plusProgram ws) (Cat.rotIds ws Q Pp) 0 = runTgt (Cat.plusProgram ws) (Cat.rotIds ws Q Pp) 0 :=
    hII.src_eq
  have hInd : ((runTgt (Cat.plusProgram ws) (Cat.rotIds ws Q Pp) 0).map Prod.fst).Nodup := hII.tgt_nodup
  have hIl : ∀ y, LetterAt (Cat.plusProgram ws) (Cat.rotIds ws Q Pp) 0 y → y ∈ (runTgt (Cat.plusProgram ws) (Cat.rotIds ws Q Pp) 0).map Prod.fst :=
    hII.letters_tgt
  have sQ := (idLike_idPorts (Cat := Cat) (ws := ws) Q).src_eq
  have sP := (idLike_idPorts (Cat := Cat) (ws := ws) Pp).src_eq
  have hsB := runSrc_rotRest (Cat := Cat) (ws := ws) (Q := Q) (Pp := Pp) (Z := Z) hsrcx
  have hlen : (runTgt (Cat.plusProgram ws) (Cat.rotIds ws Q Pp) 0).length = (runSrc (Cat.plusProgram ws) (Cat.rotRest ws Q Pp x Z) 0).length := by
    rw [runTgt_rotIds, hsB, ← sQ, ← sP]; simp
  have hIj := tensor_idPorts_noJoins Cat ws Q Pp
  have hL : ∀ N : ℕ × ℕ → Prop, LiftC (W := Cat.plusProgram ws) (.comp (Cat.rotIds ws Q Pp) (Cat.rotRest ws Q Pp x Z))
      (Cat.rotRest ws Q Pp x Z)
      (absorbBack (Cat.rotIds ws Q Pp) (Cat.rotRest ws Q Pp x Z) (Cat.plusProgram ws))
      (fun y => N (absorbBack (Cat.rotIds ws Q Pp) (Cat.rotRest ws Q Pp x Z) (Cat.plusProgram ws) y)) N := by
    intro N
    refine LiftC.withNew (ℓ := shiftL (leafCount (Cat.rotIds ws Q Pp)))
      (fun c d hcd => Relation.EqvGen.rel _ _ (joinsAt_comp_right0 hcd)) (fun y hy => ?_)
      (fun y hy => (lj_comp0 _ _ _).mpr (.inr ⟨shiftL_fst_ge _ _, by rw [unshiftL_shiftL]; exact hy⟩))
      (fun y => ?_) N
    · by_cases hl : y.1 < leafCount (Cat.rotIds ws Q Pp)
      · rcases (runLetter_comp0 (Cat.plusProgram ws) _ _ y).mp hy with ⟨-, h⟩ | ⟨h, -⟩
        · obtain ⟨vb, hvb, rfl⟩ := List.mem_map.mp (hIl _ h)
          obtain ⟨k, hk⟩ := List.getElem?_of_mem hvb
          obtain ⟨z, b, hz, he⟩ := absorbBack_tgt hInd hlen hk
          rw [he]; exact linkedAt_comp_zip0 hk hz
        · omega
      · simp only [absorbBack, hl, ↓reduceIte]
        rw [shiftL_unshiftL (not_lt.mp hl)]; exact Relation.EqvGen.refl _
    · simp only [absorbBack, shiftL, show ¬ y.1 + leafCount (Cat.rotIds ws Q Pp) < leafCount (Cat.rotIds ws Q Pp) by omega,
        ↓reduceIte, unshiftL, Nat.add_sub_cancel]
  refine ⟨RunSim.absorb hIs hIj hIl hInd hlen, hL,
    OccSim.absorb hInd hlen _ (fun q _ β hβ => ?_) (fun q _ hp0 β ks hβ hks => ?_)⟩
  · -- an occurrence of the layer, at its place in the middle part
    rcases occAt_tensor0' hβ with ⟨hl, hβQ⟩ | ⟨hl, hβP⟩
    · have hpk : rotAbsorbPk lQ (leafCount x) q β = β := ite_eq_left_iff.mpr (fun h => absurd hl h)
      rw [hpk]
      refine ⟨occAt_comp_left0 (occAt_tensor_left0 hβQ), fun p hp => ?_⟩
      obtain ⟨k, a, hk⟩ := idPorts_occ_place hβQ hp
      have hk' : k < (runSrc (Cat.plusProgram ws) (Cat.idPorts ws Q) 0).length := (List.getElem?_eq_some_iff.mp hk).1
      refine ⟨k, a, a, ?_, ?_⟩
      · rw [runTgt_rotIds, List.getElem?_append_left (by rw [← sQ]; exact hk'), ← sQ, hk]
      · rw [hsB, List.getElem?_append_left hk', hk]
    · have hpk : rotAbsorbPk lQ (leafCount x) q β = shiftB (leafCount x) β := by
        exact if_neg (show ¬ β.leaf < lQ by omega)
      rw [hpk]
      refine ⟨?_, fun p hp => ?_⟩
      · have h1 : OccAt (Cat.plusProgram ws) (.tensor x (Cat.idPorts ws Pp)) (addr q)
            (shiftB (leafCount x) (unshiftB lQ β)) := occAt_tensor_right0 hβP
        have h2 := occAt_tensor_right0 (f := Cat.idPorts ws Q) h1
        have e : shiftB lQ (shiftB (leafCount x) (unshiftB lQ β)) = shiftB (leafCount x) β := by
          obtain ⟨l, pt, o, r⟩ := β
          simp only [shiftB, unshiftB, OccBlock.mk.injEq, and_true]
          simp only at hl; omega
        rw [e] at h2
        exact occAt_comp_left0 h2
      · obtain ⟨k, a, hk⟩ := idPorts_occ_place hβP hp
        refine ⟨(runTgt (Cat.plusProgram ws) (Cat.idPorts ws Q) 0).length + k, a, a, ?_, ?_⟩
        · rw [runTgt_rotIds, getElem?_append_map_shift lQ (by rw [← sP]; exact hk)]
          exact congrArg some (Prod.ext (blockLetter_shift_unshift (W := Cat.plusProgram ws) _ lQ β hl p) rfl)
        · rw [hsB, show (runTgt (Cat.plusProgram ws) (Cat.idPorts ws Q) 0).length = (runSrc (Cat.plusProgram ws) (Cat.idPorts ws Q) 0).length by rw [sQ],
            getElem?_append_map_shift _ hk]
          simp only [shiftLB, Option.some.injEq, Prod.mk.injEq, and_true]
          refine Prod.ext ?_ rfl
          simp only [shiftL, blockLetter_fst, unshiftB, shiftB]
          omega
  · -- an occurrence of the middle part at places of its source, at the same places of the layer
    have hks' : ∀ p < ((Cat.plusProgram ws).word (addr q)).length, ∃ b,
        (runSrc (Cat.plusProgram ws) (Cat.rotRest ws Q Pp x Z) 0)[ks p]? =
          some (blockLetter (Cat.plusProgram ws) (addr q) β p, b) := fun p hp => getElem?_map_fst_pair (hks p hp)
    have ltQ : ∀ vb ∈ runSrc (Cat.plusProgram ws) (Cat.idPorts ws Q) 0, vb.1.1 < lQ := fun vb hvb => by
      have := letterAt_range (runSrc_letter (ws := Cat.plusProgram ws) (Cat.idPorts ws Q) 0 vb hvb)
      simpa using this.2
    have ltP : ∀ vb ∈ runSrc (Cat.plusProgram ws) (Cat.idPorts ws Pp) 0, vb.1.1 < leafCount (Cat.idPorts ws Pp) :=
      fun vb hvb => by
        have := letterAt_range (runSrc_letter (ws := Cat.plusProgram ws) (Cat.idPorts ws Pp) 0 vb hvb)
        simpa using this.2
    obtain ⟨b0, h0⟩ := hks' 0 hp0
    rw [hsB] at h0
    have hlt := occAt_leaf_lt (W := Cat.plusProgram ws) hβ
    rcases getElem?_append_map_cases h0 with ⟨-, h0⟩ | ⟨-, vb₀, h0, e0⟩
    · -- in the identities on `Q`
      have hl : β.leaf < lQ := by
        have := ltQ _ (List.mem_of_getElem? h0); simpa [blockLetter_fst] using this
      have hβQ : OccAt (Cat.plusProgram ws) (Cat.idPorts ws Q) (addr q) β :=
        occAt_tensor_lt (occAt_comp_lt hβ (by simp [leafCount] at hlt ⊢; omega)) hl
      refine ⟨β, occAt_tensor_left0 hβQ, fun p hp => ?_⟩
      obtain ⟨b, hb⟩ := hks' p hp
      rw [hsB] at hb
      rcases getElem?_append_map_cases hb with ⟨hk, hb⟩ | ⟨-, vb₁, -, e1⟩
      · refine ⟨b, b, ?_, ?_⟩
        · rw [runTgt_rotIds, List.getElem?_append_left (by rw [← sQ]; exact hk), ← sQ, hb]
        · rw [runSrc_rotIds, List.getElem?_append_left hk, hb]
      · exfalso
        have e1' := congrArg (fun v => v.1.1) e1
        simp only [blockLetter_fst, shiftLB, shiftL] at e1'
        omega
    · -- in the identities on `P`
      have hge : lQ + leafCount x ≤ β.leaf := by
        have := congrArg (fun v => v.1.1) e0
        simp only [blockLetter_fst, shiftLB, shiftL] at this
        omega
      have hlt' : β.leaf < leafCount (CExpr.tensor (Cat.idPorts ws Q) (.tensor x (Cat.idPorts ws Pp))) := by
        have := ltP _ (List.mem_of_getElem? h0)
        have e := congrArg (fun v => v.1.1) e0
        simp only [blockLetter_fst, shiftLB, shiftL] at e
        simp only [leafCount]; omega
      have h1 := occAt_tensor_ge (occAt_comp_lt hβ hlt') (show lQ ≤ β.leaf by omega)
      have h2 := occAt_tensor_ge h1 (show leafCount x ≤ (unshiftB lQ β).leaf by simp [unshiftB]; omega)
      have h3 := occAt_tensor_right0 (f := Cat.idPorts ws Q) h2
      have eD : shiftB lQ (unshiftB (leafCount x) (unshiftB lQ β)) = unshiftB (leafCount x) β := by
        obtain ⟨l, pt, o, r⟩ := β
        simp only [shiftB, unshiftB, OccBlock.mk.injEq, and_true]
        simp only at hge; omega
      rw [eD] at h3
      refine ⟨unshiftB (leafCount x) β, h3, fun p hp => ?_⟩
      obtain ⟨b, hb⟩ := hks' p hp
      rw [hsB] at hb
      rcases getElem?_append_map_cases hb with ⟨-, hb⟩ | ⟨hk, vb₁, hb, e1⟩
      · exfalso
        have := ltQ _ (List.mem_of_getElem? hb)
        simp only [blockLetter_fst] at this
        omega
      · have hk' : (runSrc (Cat.plusProgram ws) (Cat.idPorts ws Q) 0).length + (ks p -
            (runSrc (Cat.plusProgram ws) (Cat.idPorts ws Q) 0).length) = ks p := by omega
        have hD : blockLetter (Cat.plusProgram ws) (addr q) (unshiftB (leafCount x) β) p = shiftL lQ vb₁.1 := by
          refine Prod.ext ?_ (congrArg (fun v => v.1.2) e1)
          have := congrArg (fun v => v.1.1) e1
          simp only [blockLetter_fst, shiftLB, shiftL, unshiftB] at this ⊢
          omega
        refine ⟨vb₁.2, vb₁.2, ?_, ?_⟩
        · rw [runTgt_rotIds, ← sQ, ← hk', getElem?_append_map_shift lQ (by rw [← sP]; exact hb), hD]
          rfl
        · rw [runSrc_rotIds, ← hk', getElem?_append_map_shift lQ hb, hD]
          rfl

end Absorb

end SymPlGH.Paper.Section14Record

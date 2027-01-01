module

public import SymPlGH.Paper.Section14RecordZstarGateFrames
public import SymPlGH.Paper.Section14RecordPlusEntryIslandSitesAlg
public import SymPlGH.Paper.Section14RecordPlusEntryPrivReadingVars
public import SymPlGH.Paper.Section14RecordPlusEvalIsland

/-!
# The decoders of an island core and their kept reads (Section 14.10, Lemma 14.46;
Lemma 14.37)

An expression **built from decoders** (`DecGood`) is built by composites and tensor products from leaves without
variables and decoders reading from the empty word. Its variables are those of its decoders in order: the occurrence
and the reads of the outputs of each, so that the island sources of its decoders (`decSrc`) have one entry per
variable (`decGood_length`). It reads and selects well (`decGood_rdGood`, `decGood_selGood`), and when every output of
a decoder kept from a listed readout at a leg carrying a variable is read forwards, its kept selections are forward
(`decGood_mask`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {n : ℕ} {S : CouponSignature n}

/-- **The island sources of a list of decoders**, the listed readouts counted from `base`. -/
def decSrc (R : List (ℕ × WrapUnit S)) (base : ℕ) (D : List (Fin S.coupons × ℕ)) : List (Option ℕ) :=
  (D.zipIdx).flatMap fun dm => decoderSrc R[base + dm.2]? dm.1.2

theorem decSrc_append (R : List (ℕ × WrapUnit S)) (base : ℕ) (D₁ D₂ : List (Fin S.coupons × ℕ)) :
    decSrc R base (D₁ ++ D₂) = decSrc R base D₁ ++ decSrc R (base + D₁.length) D₂ := by
  unfold decSrc
  rw [zipIdx_append_flatMap]
  congr 1
  refine List.flatMap_congr fun p _ => ?_
  rw [show base + (p.2 + D₁.length) = base + D₁.length + p.2 by omega]

theorem islandSites_eq_decSrc (fc : Fin S.coupons → Bool) {d : ℕ} (c₁ : Fin d) (c c' : CExpr S) :
    (islandSites fc c₁ c c').1 = decSrc (readoutUnits fc 0 (wrapUnits c)) 0 (decoderUnits c') := by
  simp [islandSites, decSrc]

/-- **An expression built from decoders reading from the empty word.** -/
inductive DecGood : CExpr S → Prop
  | comp {f g : CExpr S} : DecGood f → DecGood g → (∀ ls, f ≠ .select ls) → DecGood (.comp f g)
  | tensor {f g : CExpr S} : DecGood f → DecGood g → DecGood (.tensor f g)
  | atom {d : CExpr S} : CExpr.varKinds d = [] → (∀ ls, d ≠ .select ls) → (∀ f g, d ≠ .comp f g) →
      (∀ f g, d ≠ .tensor f g) → DecGood d
  | dec {k : Fin S.coupons} {a : ℕ} : S.input k = [] → DecGood (decoderExpr k a)

theorem decoderUnits_decoderExpr (k : Fin S.coupons) (a : ℕ) :
    decoderUnits (decoderExpr k a) = [(k, (S.output k).dropLast.length)] := rfl

theorem decoderUnits_comp_ns {f : CExpr S} (g : CExpr S) (hf : ∀ ls, f ≠ .select ls) :
    decoderUnits (.comp f g) = decoderUnits f ++ decoderUnits g := by
  cases f with
  | select ls => exact absurd rfl (hf ls)
  | _ => rfl

theorem decoderUnits_atom {d : CExpr S} (hc : ∀ f g, d ≠ .comp f g) (ht : ∀ f g, d ≠ .tensor f g) :
    decoderUnits d = [] := by
  cases d <;> first | rfl | exact absurd rfl (hc _ _) | exact absurd rfl (ht _ _)

theorem nVars_decoderExpr_kept {k : Fin S.coupons} (hk : S.input k = []) (a : ℕ) :
    nVars (decoderExpr k a) = 1 + (S.output k).dropLast.length := by
  simp [decoderExpr, nVars, CExpr.varKinds, hk]
  omega

theorem length_decoderSrc (ru : Option (ℕ × WrapUnit S)) (m : ℕ) : (decoderSrc ru m).length = 1 + m := by
  unfold decoderSrc
  split <;> simp <;> omega

/-- **The island sources of the decoders have one entry per variable.** -/
theorem decGood_length (R : List (ℕ × WrapUnit S)) :
    ∀ {c : CExpr S}, DecGood c → ∀ base, (decSrc R base (decoderUnits c)).length = nVars c
  | _, .comp (f := f) (g := g) hf hg hns, base => by
      rw [decoderUnits_comp_ns g hns, decSrc_append, List.length_append, decGood_length R hf base,
        decGood_length R hg _, nVars_comp_sites]
  | _, .tensor (f := f) (g := g) hf hg, base => by
      show (decSrc R base (decoderUnits f ++ decoderUnits g)).length = _
      rw [decSrc_append, List.length_append, decGood_length R hf base, decGood_length R hg _, nVars_tensor_sites]
  | _, .atom hk hs hc ht, base => by
      rw [decoderUnits_atom hc ht]
      simp [decSrc, nVars, hk]
  | _, .dec (k := k) (a := a) hk, base => by
      rw [decoderUnits_decoderExpr, nVars_decoderExpr_kept hk]
      simp [decSrc, length_decoderSrc]

theorem selMaskAt_append {ob : Fin n → Bool} {x y c : CExpr S} {s₁ s₂ : List (Option ℕ)}
    (hx : SelMaskAt ob x s₁) (hy : SelMaskAt ob y s₂) (hl : s₁.length = nVars x)
    (hleaf : ∀ o, leavesFrom c o = leavesFrom x o ++ leavesFrom y (o + leafCount x))
    (hvar : ∀ vb o, varLetters c vb o = varLetters x vb o ++ varLetters y (vb + nVars x) (o + leafCount x)) :
    SelMaskAt ob c (s₁ ++ s₂) := by
  have h := selMaskAt_cat (d := 0) (sx := (s₁, [])) (sy := (s₂, [])) hx hy hl hleaf hvar
  have e : shiftSrc 0 s₂ = s₂ := by simp [shiftSrc]
  simpa [catSites, e] using h

/-- **The kept selections of an expression built from decoders are forward** when every output of a decoder kept
from a listed readout at a leg carrying a variable is read forwards. -/
theorem decGood_mask {ob : Fin n → Bool} (R : List (ℕ × WrapUnit S)) :
    ∀ {c : CExpr S}, DecGood c → ∀ base, (∀ (idx : ℕ) (kd : Fin S.coupons) (m : ℕ),
      (decoderUnits c)[idx]? = some (kd, m) → ∀ (off : ℕ) (u : WrapUnit S), R[base + idx]? = some (off, u) →
        ∀ o, u.2.2.getD o false = true → ∃ b, ((S.output kd).dropLast)[o]? = some b ∧ ob b = false) →
      SelMaskAt ob c (decSrc R base (decoderUnits c))
  | _, .comp (f := f) (g := g) hf hg hns, base, hA => by
      rw [decoderUnits_comp_ns g hns] at hA ⊢
      rw [decSrc_append]
      refine selMaskAt_append (decGood_mask R hf base (fun idx kd m h => hA idx kd m ?_))
        (decGood_mask R hg _ (fun idx kd m h off u hR => hA ((decoderUnits f).length + idx) kd m ?_ off u ?_))
        (decGood_length R hf base) (fun _ => rfl) (fun _ _ => rfl)
      · rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1]; exact h
      · rw [List.getElem?_append_right (by omega)]; simpa using h
      · rwa [show base + ((decoderUnits f).length + idx) = base + (decoderUnits f).length + idx by omega]
  | _, .tensor (f := f) (g := g) hf hg, base, hA => by
      have hd : decoderUnits (CExpr.tensor f g) = decoderUnits f ++ decoderUnits g := rfl
      rw [hd] at hA ⊢
      rw [decSrc_append]
      refine selMaskAt_append (decGood_mask R hf base (fun idx kd m h => hA idx kd m ?_))
        (decGood_mask R hg _ (fun idx kd m h off u hR => hA ((decoderUnits f).length + idx) kd m ?_ off u ?_))
        (decGood_length R hf base) (fun _ => rfl) (fun _ _ => rfl)
      · rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1]; exact h
      · rw [List.getElem?_append_right (by omega)]; simpa using h
      · rwa [show base + ((decoderUnits f).length + idx) = base + (decoderUnits f).length + idx by omega]
  | _, .atom hk hs hc ht, base, _ => selMaskAt_noSel (noSel_atom hs hc ht) _
  | _, .dec (k := k) (a := a) hk, base, hA => by
      rw [decoderUnits_decoderExpr] at hA ⊢
      intro vb o q ls j v hm hv hkept
      have hl : leavesFrom (decoderExpr k a) o = [(o, .select (S.input k)), (o + 1, .occ k),
          (o + 1 + 1, .select (S.output k).dropLast), (o + 1 + 1 + 1, .identity (a, false))] := by
        simp [decoderExpr, leavesFrom, leafCount]
      have hvl : varLetters (decoderExpr k a) vb o = (List.range (S.output k).dropLast.length).map
          (fun j => ((o + 1 + 1, (S.output k).dropLast.length + j), vb + 1 + j)) := by
        simp [decoderExpr, varLetters, nVars, CExpr.varKinds, hk, leafCount]
      rw [hl] at hm
      rw [hvl] at hv
      obtain ⟨j', hj', hjv⟩ := List.mem_map.mp hv
      simp only [Prod.mk.injEq] at hjv
      obtain ⟨⟨hq, hjj⟩, rfl⟩ := hjv
      simp only [List.mem_cons, List.mem_singleton, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨h1, -⟩ | ⟨-, h2⟩ | ⟨-, h3⟩ | ⟨-, h4⟩
      · omega
      · cases h2
      · cases h3
        rw [List.mem_range] at hj'
        have hjj' : j' = j := by omega
        subst hjj'
        simp only [decSrc, List.zipIdx, List.flatMap_cons, List.flatMap_nil, List.append_nil, Nat.add_zero] at hkept
        rw [show vb + 1 + j' - vb = j' + 1 by omega] at hkept
        unfold decoderSrc at hkept
        split at hkept
        · rename_i off u hR
          rw [List.getElem?_cons_succ, List.getElem?_map, List.getElem?_range hj'] at hkept
          simp only [Option.map_some] at hkept
          unfold outPos at hkept
          split at hkept
          · rename_i hflag
            exact hA 0 k _ rfl off u (by simpa using hR) j' hflag
          · exact absurd rfl hkept
        · rw [List.getElem?_cons_succ, List.getElem?_replicate] at hkept
          split at hkept
          · exact absurd rfl hkept
          · omega
      · cases h4

theorem decGood_rdGood {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {wsE : WordProgram}
    {ob : Fin R.letters → Bool} {trL : ℕ} {rootK : CExpr R.signature → Prop} :
    ∀ {c : CExpr R.signature}, DecGood c → RdGood wsE ob trL rootK c
  | _, .comp hf hg _ => .comp (decGood_rdGood hf) (decGood_rdGood hg)
  | _, .tensor hf hg => .tensor (decGood_rdGood hf) (decGood_rdGood hg)
  | d, .atom hk hs hc ht => .atom (fun a h => by rw [h] at hk; simp [CExpr.varKinds] at hk) hc ht
  | _, .dec _ => .comp (.atom (fun _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ h => by cases h))
      (.comp (.atom (fun _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ h => by cases h))
        (.tensor (.atom (fun _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ h => by cases h))
          (.atom (fun _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ h => by cases h))))

theorem decGood_selGood {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} :
    ∀ {c : CExpr R.signature}, DecGood c → SelGood c
  | _, .comp hf hg _ => .comp (decGood_selGood hf) (decGood_selGood hg)
  | _, .tensor hf hg => .tensor (decGood_selGood hf) (decGood_selGood hg)
  | _, .atom _ hs hc ht => .atom hs hc ht
  | _, .dec (k := k) hk => by
      show SelGood (.comp (.select (R.signature.input k)) _)
      rw [hk]
      exact .comp .empty .afterOccId

section Island

variable {n : ℕ} {S : CouponSignature n} (I : IslandPorts S)

theorem decGood_identity (q : ℕ × Bool) : DecGood (S := S) (.identity q) :=
  .atom rfl (fun _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ h => by cases h)

theorem decGood_cap (q : ℕ × Bool) : DecGood (S := S) (.cap q) :=
  .atom rfl (fun _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ h => by cases h)

theorem decGood_table (l : ℕ) (s t : ℕ × Bool) : DecGood (S := S) (.table l s t) :=
  .atom rfl (fun _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ h => by cases h)

/-- **The enlarged recursion of a tree is built from decoders** when every decoder reads from the empty word. -/
theorem decGood_islandBody (hdec : ∀ l d, I.dec l = some d → S.input d = []) :
    ∀ (g : GTree) (k : ℕ) (e : CExpr S), islandBody I g k = some e → DecGood e
  | .unit, _, _, h => by simp [islandBody] at h
  | .prod a b, k, e, h => by
      cases ha : islandBody I a k with
      | none =>
          cases hb : islandBody I b (k + a.islandWords) with
          | none => simp [islandBody, ha, hb] at h
          | some eb =>
              simp only [islandBody, ha, hb, Option.some.injEq] at h
              subst h
              exact decGood_islandBody hdec b _ eb hb
      | some ea =>
          cases hb : islandBody I b (k + a.islandWords) with
          | none =>
              simp only [islandBody, ha, hb, Option.some.injEq] at h
              subst h
              exact decGood_islandBody hdec a k ea ha
          | some eb =>
              simp only [islandBody, ha, hb, Option.some.injEq] at h
              subst h
              exact .comp (decGood_table _ _ _) (.tensor (decGood_islandBody hdec a k ea ha)
                (decGood_islandBody hdec b _ eb hb)) (fun _ h => by cases h)
  | .strip Y c, k, e, h => by
      simp only [islandBody, Option.map_eq_some_iff] at h
      obtain ⟨e', he', rfl⟩ := h
      exact .comp (decGood_table _ _ _) (.tensor (decGood_identity _) (.tensor (decGood_islandBody hdec c _ e' he')
        (decGood_identity _))) (fun _ h => by cases h)
  | .dec l Z, k, e, h => by
      simp only [islandBody, Option.map_eq_some_iff] at h
      obtain ⟨d, hd, rfl⟩ := h
      exact .comp (.tensor (decGood_identity _) (.tensor (.comp (.tensor (.dec (hdec l d hd)) (decGood_identity _))
          (.tensor (decGood_identity _) (.tensor (decGood_cap _) (decGood_identity _))) (fun _ h => by cases h))
        (decGood_identity _))) (decGood_table _ _ _) (fun _ h => by cases h)

end Island

end SymPlGH.Paper.Section14Record

module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivValuesReadBackKept
public import SymPlGH.Paper.Section14RecordPlusEntryPrivReadingLifts
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandDecoderSources
public import SymPlGH.Paper.Section14RecordPlusEntryIslandSitesBank
public import SymPlGH.Paper.Section14RecordPlusEntrySitesSeparate

/-!
# The sources of the private copies of the occurrences (Section 14.10; Lemma 14.23, Lemma 14.43)

Sites of a pair of expressions **send occurrences to occurrences** (`OccsBack`, on the lists of the kinds of the
variables of the two expressions) when they have one forced entry per public variable, one source per private
variable, every source a public variable, and every private variable whose source is the variable of an occurrence is
itself the variable of an occurrence. This passes through composites and tensor products (`occsBack_cat`), holds at
equal subterms (`occsBack_reflN`), at a chain of legs read by one reader layer (`occsBack_chain`), and at the island
sites with the bank start of a detached tree whose variables stand in its local tensors against an island core built
from decoders (`occsBack_islandSitesB_detached`): the occurrence of a decoder has the occurrence of its listed readout
as its source, every other read of the decoder a reader on a target leg of the readout. Node by node
(`pairNodeSites_occs`, `jointFrom_occs`) the sites of the comparison of `D⁺` with its evaluation send occurrences to
occurrences (`pairOccs_siteFrom`), so the source of a private reader is a public reader: a reader variable of the
evaluation expression is the private copy of a reader variable of `D⁺` or an added variable
(`privVarOf_or_added_of_occs`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## Sites sending occurrences to occurrences -/

section Occs

variable {n : ℕ} {S : CouponSignature n} {d : ℕ}

/-- **Sites sending occurrences to occurrences**, on the kinds `k` of the public variables and `k'` of the private
ones: one forced entry per public variable, one source per private variable, every source a public variable, and every
private variable whose source is the variable of an occurrence is the variable of an occurrence. -/
def OccsBack (k k' : List (Option (Fin n))) (s : List (Option ℕ) × List (Option (Fin d))) : Prop :=
  s.2.length = k.length ∧ s.1.length = k'.length ∧ (∀ o ∈ s.1, ∀ i ∈ o, i < k.length) ∧
    ∀ j i : ℕ, s.1[j]? = some (some i) → k[i]? = some none → k'[j]? = some none

/-- **Sites of a pair of expressions sending occurrences to occurrences.** -/
abbrev PairOccs (c c' : CExpr S) (s : List (Option ℕ) × List (Option (Fin d))) : Prop :=
  OccsBack (CExpr.varKinds c) (CExpr.varKinds c') s

theorem occsBack_cat {kf kf' kg kg' : List (Option (Fin n))} {sf sg : List (Option ℕ) × List (Option (Fin d))}
    (hf : OccsBack kf kf' sf) (hg : OccsBack kg kg' sg) : OccsBack (kf ++ kg) (kf' ++ kg') (catSites sf sg) := by
  obtain ⟨f1, f2, f3, f4⟩ := hf
  obtain ⟨g1, g2, g3, g4⟩ := hg
  refine ⟨by simp [catSites, f1, g1], by simp [catSites, shiftSrc, f2, g2], ?_, ?_⟩
  · intro o ho i hi
    simp only [catSites, List.mem_append, shiftSrc, List.mem_map] at ho
    rcases ho with ho | ⟨o', ho', rfl⟩
    · have := f3 o ho i hi
      simp only [List.length_append]
      omega
    · obtain ⟨i', hi', rfl⟩ := Option.mem_map.mp hi
      have := g3 o' ho' i' hi'
      simp only [List.length_append, f1]
      omega
  · intro j i hj hi
    by_cases hlt : j < sf.1.length
    · rw [getElem?_catSites_left hlt] at hj
      have hib : i < kf.length := f3 _ (List.mem_of_getElem? hj) i rfl
      rw [List.getElem?_append_left hib] at hi
      rw [List.getElem?_append_left (by rw [← f2]; exact hlt)]
      exact f4 j i hj hi
    · obtain ⟨j₀, rfl⟩ : ∃ j₀, j = sf.1.length + j₀ := ⟨j - sf.1.length, by omega⟩
      rw [getElem?_catSites_right] at hj
      cases hsj : sg.1[j₀]? with
      | none => rw [hsj] at hj; cases hj
      | some o =>
          rw [hsj] at hj
          cases o with
          | none => cases hj
          | some i₀ =>
              simp only [Option.map_some, Option.some.injEq] at hj
              subst hj
              rw [f1, List.getElem?_append_right (by omega), show i₀ + kf.length - kf.length = i₀ by omega] at hi
              rw [f2, List.getElem?_append_right (by omega), show kf'.length + j₀ - kf'.length = j₀ by omega]
              exact g4 j₀ i₀ hsj hi

theorem occsBack_congr {k k' l l' : List (Option (Fin n))} {s : List (Option ℕ) × List (Option (Fin d))}
    (h : OccsBack k k' s) (e : k = l) (e' : k' = l') : OccsBack l l' s := by
  subst e e'
  exact h

theorem occsBack_nil : OccsBack (n := n) (d := d) [] [] ([], []) :=
  ⟨rfl, rfl, by simp, fun j i h => by simp at h⟩

/-- **Equal subterms send occurrences to occurrences.** -/
theorem occsBack_reflN (k : List (Option (Fin n))) : OccsBack k k (reflN (d := d) k.length) := by
  refine ⟨by simp [reflN], by simp [reflN], ?_, fun j i hj hi => ?_⟩
  · intro o ho i hi
    simp only [reflN, List.mem_map, List.mem_range] at ho
    obtain ⟨a, ha, rfl⟩ := ho
    simp only [Option.mem_def, Option.some.injEq] at hi
    omega
  · simp only [reflN, List.getElem?_map] at hj
    obtain ⟨j', hj1, hj2⟩ := Option.map_eq_some_iff.mp hj
    obtain ⟨hjl, hjv⟩ := List.getElem?_eq_some_iff.mp hj1
    simp only [List.getElem_range] at hjv
    cases hj2
    subst hjv
    exact hi

/-- The sources of a chain of legs carrying one variable at most each are its variables. -/
theorem chainSrc_bound : ∀ c : CExpr S, LegChainOne c → ∀ o ∈ chainSrc c, ∀ i ∈ o, i < (CExpr.varKinds c).length
  | .identity _, _ => by simp [chainSrc]
  | .tensor l rest, ⟨⟨_, hn⟩, hr⟩ => by
      intro o ho i hi
      have ih := chainSrc_bound rest hr
      have hk : (CExpr.varKinds (CExpr.tensor l rest)).length = nVars l + (CExpr.varKinds rest).length := by
        simp [CExpr.varKinds, nVars]
      rw [hk]
      simp only [chainSrc] at ho
      split_ifs at ho with hl
      · simp only [hl, ↓reduceIte] at hn
        rcases List.mem_cons.mp ho with rfl | ho
        · simp only [Option.mem_def, Option.some.injEq] at hi
          omega
        · simp only [shiftSrc, List.mem_map] at ho
          obtain ⟨o', ho', rfl⟩ := ho
          obtain ⟨i', hi', rfl⟩ := Option.mem_map.mp hi
          have := ih o' ho' i' hi'
          omega
      · rcases List.mem_cons.mp ho with rfl | ho
        · simp at hi
        · have := ih o ho i hi
          omega
  | .occ _, h | .read _, h | .select _, h | .table _ _ _, h | .cup _, h | .cap _, h | .comp _ _, h =>
      by simp [LegChainOne] at h

/-- **A chain of legs read by one reader layer sends occurrences to occurrences**: it carries no occurrence. -/
theorem occsBack_chain (c : CExpr S) (hc : LegChainOne c) (ls : List (Fin n)) (hl : (chainSrc c).length = ls.length) :
    PairOccs c (.select ls) ((chainSrc c, chainForced c) : List (Option ℕ) × List (Option (Fin d))) := by
  refine ⟨(keepsAt_chain (d := d) c hc).1, by simp [CExpr.varKinds, hl], chainSrc_bound c hc, fun j i _ hi => ?_⟩
  have hk := kinds_legChainOne c hc
  have h1 : ((CExpr.varKinds c).map Option.isSome)[i]? = some false := by rw [List.getElem?_map, hi]; rfl
  rw [hk, List.getElem?_replicate] at h1
  split_ifs at h1
  cases h1

end Occs

/-! ## The island sites -/

section Island

variable {n : ℕ} {S : CouponSignature n} {d : ℕ}

/-- **The variables of a listed readout stand at its place** among the variables of the local tensors. -/
theorem getElem?_flatMap_unitBits_readout (fc : Fin S.coupons → Bool) :
    ∀ (base : ℕ) (U : List (WrapUnit S)) (off : ℕ) (u : WrapUnit S), (off, u) ∈ readoutUnits fc base U →
      ∀ t, t < u.nVars → (U.flatMap unitBits)[off - base + t]? = (unitBits u)[t]?
  | _, [], _, _, h => by simp [readoutUnits] at h
  | base, v :: U, off, u, h => by
      intro t ht
      simp only [readoutUnits, List.mem_append] at h
      rw [List.flatMap_cons]
      rcases h with h | h
      · split_ifs at h
        · simp at h
        · simp only [List.mem_singleton, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          rw [Nat.sub_self, Nat.zero_add, List.getElem?_append_left (by rw [length_unitBits]; exact ht)]
      · have hb := mem_readoutUnits_bound fc (base + v.nVars) U (off, u) h
        have := getElem?_flatMap_unitBits_readout fc (base + v.nVars) U off u h t ht
        simp only at hb
        rw [List.getElem?_append_right (by rw [length_unitBits]; omega), length_unitBits,
          show off - base + t - v.nVars = off - (base + v.nVars) + t by omega]
        exact this

theorem getElem?_unitBits_target (u : WrapUnit S) {c : ℕ} (hc : c < u.2.2.count true) :
    (unitBits u)[u.2.1.count true + 1 + c]? = some true := by
  unfold unitBits
  rw [List.getElem?_append_right (by simp), List.length_append, List.length_replicate, List.length_singleton,
    show u.2.1.count true + 1 + c - (u.2.1.count true + 1) = c by omega, List.getElem?_replicate]
  simp [hc]

end Island

section Decoders

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L}

/-- **The first variable of a decoder of an expression built from decoders is its occurrence.** -/
theorem decGood_occ : ∀ {c : CExpr R₀.signature}, DecGood c → ∀ (m : ℕ) (du : Fin R₀.signature.coupons × ℕ),
    (decoderUnits c)[m]? = some du → (CExpr.varKinds c)[decOff (decoderUnits c) m]? = some none
  | _, .comp (f := f) (g := g) hf hg hns, m, du, hm => by
      rw [decoderUnits_comp_ns g hns] at hm ⊢
      have hlf := decGood_length ([] : List (ℕ × WrapUnit R₀.signature)) hf 0
      rw [length_decSrc] at hlf
      show (CExpr.varKinds f ++ CExpr.varKinds g)[_]? = _
      by_cases hlt : m < (decoderUnits f).length
      · rw [List.getElem?_append_left hlt] at hm
        rw [decOff_append_left _ _ (le_of_lt hlt)]
        have ih := decGood_occ hf m du hm
        rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp ih).1]
        exact ih
      · obtain ⟨m', rfl⟩ : ∃ m', m = (decoderUnits f).length + m' := ⟨m - (decoderUnits f).length, by omega⟩
        rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left] at hm
        rw [decOff_append_right, hlf, List.getElem?_append_right (by simp [nVars]),
          show nVars f + decOff (decoderUnits g) m' - (CExpr.varKinds f).length = decOff (decoderUnits g) m' by
            simp [nVars]]
        exact decGood_occ hg m' du hm
  | _, .tensor (f := f) (g := g) hf hg, m, du, hm => by
      have hd : decoderUnits (CExpr.tensor f g) = decoderUnits f ++ decoderUnits g := rfl
      rw [hd] at hm ⊢
      have hlf := decGood_length ([] : List (ℕ × WrapUnit R₀.signature)) hf 0
      rw [length_decSrc] at hlf
      show (CExpr.varKinds f ++ CExpr.varKinds g)[_]? = _
      by_cases hlt : m < (decoderUnits f).length
      · rw [List.getElem?_append_left hlt] at hm
        rw [decOff_append_left _ _ (le_of_lt hlt)]
        have ih := decGood_occ hf m du hm
        rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp ih).1]
        exact ih
      · obtain ⟨m', rfl⟩ : ∃ m', m = (decoderUnits f).length + m' := ⟨m - (decoderUnits f).length, by omega⟩
        rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left] at hm
        rw [decOff_append_right, hlf, List.getElem?_append_right (by simp [nVars]),
          show nVars f + decOff (decoderUnits g) m' - (CExpr.varKinds f).length = decOff (decoderUnits g) m' by
            simp [nVars]]
        exact decGood_occ hg m' du hm
  | _, .atom _ _ hc ht, m, du, hm => by
      rw [decoderUnits_atom hc ht] at hm
      simp at hm
  | _, .dec (k := k) (a := a) hk, m, du, hm => by
      rw [decoderUnits_decoderExpr] at hm ⊢
      cases m with
      | zero => simp [decOff, decoderExpr, CExpr.varKinds, hk]
      | succ m => simp at hm

variable {d : ℕ}

/-- **The island sites of a tree whose variables stand in its local tensors against a core built from decoders send
occurrences to occurrences**: the occurrence of a decoder has the occurrence of its listed readout as its source,
every other read of a decoder a reader on a target leg of the readout. -/
theorem occsBack_islandSites (fc : Fin R₀.signature.coupons → Bool) (c₁ : Fin d) {c core : CExpr R₀.signature}
    (hU : UnitsOnly c) (hcore : DecGood core) : PairOccs c core (islandSites fc c₁ c core) := by
  have hkU := kinds_unitsOnly c hU
  have hlenU : (CExpr.varKinds c).length = ((wrapUnits c).map WrapUnit.nVars).sum := by
    have := congrArg List.length hkU
    rw [List.length_map, List.length_flatMap] at this
    rw [this]
    congr 1
    exact List.map_congr_left fun u _ => length_unitBits u
  refine ⟨?_, ?_, ?_, ?_⟩
  · show (unitsForced fc c₁ (wrapUnits c)).length = _
    rw [length_unitsForced_eq, hlenU]
  · rw [islandSites_eq_decSrc, decGood_length _ hcore 0]
  · intro o ho i hi
    rw [hlenU]
    exact islandSitesU_src_bound fc c₁ (wrapUnits c) (decoderUnits core) o ho i hi
  · intro j i hj hi
    rw [islandSites_eq_decSrc] at hj
    obtain ⟨m, q, du, hm, hq, rfl, hs⟩ := decSrc_getElem?_inv _ (decoderUnits core) 0 j _ hj
    cases q with
    | zero => exact decGood_occ hcore m du hm
    | succ q =>
        exfalso
        rw [Nat.zero_add] at hs
        cases hR : (readoutUnits fc 0 (wrapUnits c))[m]? with
        | none =>
            rw [hR] at hs
            simp only [decoderSrc, List.getElem?_cons_succ, List.getElem?_replicate] at hs
            split_ifs at hs
            cases hs
        | some p =>
            obtain ⟨off, u⟩ := p
            rw [hR] at hs
            simp only [decoderSrc, List.getElem?_cons_succ, List.getElem?_map] at hs
            obtain ⟨q', hq1, hq2⟩ := Option.map_eq_some_iff.mp hs
            obtain ⟨hql, hqv⟩ := List.getElem?_eq_some_iff.mp hq1
            simp only [List.getElem_range] at hqv
            subst hqv
            unfold outPos at hq2
            split_ifs at hq2 with ho
            · simp only [Option.some.injEq] at hq2
              subst hq2
              have hct := count_take_lt _ q ho
              have hpos := getElem?_flatMap_unitBits_readout fc 0 (wrapUnits c) off u (List.mem_of_getElem? hR)
                (u.2.1.count true + 1 + (u.2.2.take q).count true) (by simp only [WrapUnit.nVars]; omega)
              rw [getElem?_unitBits_target u hct, Nat.sub_zero] at hpos
              have h1 : ((CExpr.varKinds c).map Option.isSome)[off + (u.2.1.count true + 1 +
                  (u.2.2.take q).count true)]? = some true := by rw [hkU, hpos]
              rw [List.getElem?_map, show off + (u.2.1.count true + 1 + (u.2.2.take q).count true) =
                off + u.2.1.count true + 1 + (u.2.2.take q).count true by omega, hi] at h1
              cases h1

end Decoders

section Bank

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram) {d : ℕ}

/-- **The island sites with the bank start of a detached tree send occurrences to occurrences**: the reads of the
bank wire are kept as they are, the occurrence of the inclusion is forced, and the rest is `occsBack_islandSites`. -/
theorem occsBack_islandSitesB_detached (fc : Fin P.R.signature.coupons → Bool) (c₁ : Fin d)
    (lg : ℕ → Letter → CExpr P.R.signature) (hlg : ∀ o a, legPiece (lg o a) = true)
    (k : Fin P.R.signature.coupons) (hk : fc k = true) (x cT cF : Letter) (hx : IsBankLeg (lg 0 x))
    (hT : ∃ p, lg 1 cT = .identity p) (hF : ∃ p, lg 2 cF = .identity p) (a b g : CExpr P.R.signature)
    (e : ℕ × Bool) (l : ℕ) (pN root : ℕ × Bool) (core : CExpr P.R.signature)
    (hU : UnitsOnly (.comp (Cat.wrapOcc ws lg k [x] [cT, cF]) (.comp (.tensor a b) g))) (hcore : DecGood core) :
    PairOccs (.comp (Cat.wrapOcc ws lg k [x] [cT, cF]) (.comp (.tensor a b) g))
      (.tensor (.identity e) (.comp (Cat.readsAt ws lg 0 [x]) (.comp (.table l pN root) core)))
      (islandSitesB fc c₁ (.comp (Cat.wrapOcc ws lg k [x] [cT, cF]) (.comp (.tensor a b) g))
        (.tensor (.identity e) (.comp (Cat.readsAt ws lg 0 [x]) (.comp (.table l pN root) core)))) := by
  rw [islandSitesB_detached Cat ws P.X ws fc c₁ lg hlg k hk x cT cF hx hT hF a b g e l pN root core]
  have hU' : UnitsOnly (CExpr.comp (CExpr.tensor a b) g) :=
    ((unitsOnly_comp_of_not (fun k' g' h => by cases h)).mp hU).2
  have hI := occsBack_islandSites (d := d) fc c₁ hU' hcore
  set R := Cat.readsAt ws lg 0 [x] with hR
  have hsR : ((reflSrc P.X ws R, reflForced P.X ws R) : List (Option ℕ) × List (Option (Fin d))) =
      reflN (CExpr.varKinds R).length := by
    have h1 := reflSites_bankLeg (d := d) P.X ws hx (Cat.emptyAddr ws, false)
    have hr : R = .tensor (lg 0 x) (.identity (Cat.emptyAddr ws, false)) := rfl
    rw [hr, h1]
    rcases hx with ⟨y, hy⟩ | ⟨p, hy⟩
    · rw [hy]; simp [isReadLeg, reflN, CExpr.varKinds]
    · rw [hy]; simp [isReadLeg, reflN, CExpr.varKinds]
  have h2 : reflForced (d := d) P.X ws R = (reflN (d := d) (CExpr.varKinds R).length).2 := by rw [← hsR]
  have h1 : reflSrc P.X ws R = (reflN (d := d) (CExpr.varKinds R).length).1 := by
    have := congrArg Prod.fst hsR
    simpa using this
  have hF0 : OccsBack (n := P.R.letters) [none] [] (([], [some c₁]) : List (Option ℕ) × List (Option (Fin d))) :=
    ⟨rfl, rfl, by simp, fun j i h => by simp at h⟩
  have hcat := occsBack_cat (occsBack_reflN (d := d) (CExpr.varKinds R)) (occsBack_cat hF0 hI)
  obtain ⟨pT, hpT⟩ := hT
  obtain ⟨pF, hpF⟩ := hF
  refine occsBack_congr (k := CExpr.varKinds R ++ ([none] ++ CExpr.varKinds (CExpr.comp (CExpr.tensor a b) g)))
    (k' := CExpr.varKinds R ++ ([] ++ CExpr.varKinds core)) ?_ ?_ ?_
  · simp only [catSites, List.nil_append] at hcat
    rw [h1, h2]
    simpa [catSites] using hcat
  · simp [PlusCatalogue.wrapOcc, PlusCatalogue.readsAt, CExpr.varKinds, hpT, hpF, hR]
  · simp [CExpr.varKinds, hR]

end Bank

/-! ## Node by node -/

section Nodes

variable {P : PlusData} (Cat : PlusCatalogue P) (Ev : EvalData (P := P)) (K : RecordKit) {d : ℕ}

/-- **The sites of a fixed tensor read at its outputs send occurrences to occurrences.** -/
theorem occsBack_fixed (ws : WordProgram) (lg : ℕ → Letter → CExpr P.R.signature) (hlo : ∀ o a, LegOne (lg o a))
    (k : Fin P.R.signature.coupons) (u v : Word) :
    PairOccs (Cat.wrapOcc ws lg k u v)
      (.comp (Cat.readsAt ws lg 0 u) (.comp (.occ k) (.select (v.map P.X.letterOf))))
      (catSites (reflN (d := d) (CExpr.varKinds (Cat.readsAt ws lg 0 u)).length)
        (catSites (reflN 1) (chainSrc (Cat.readsAt ws lg u.length v), chainForced (Cat.readsAt ws lg u.length v)))) := by
  have hl : (chainSrc (Cat.readsAt ws lg u.length v)).length = (v.map P.X.letterOf).length := by
    rw [chainSrc_readsAt, length_flagSrc, length_legFlagsOf, List.length_map]
  exact occsBack_cat (occsBack_reflN _) (occsBack_cat (occsBack_reflN [none])
    (occsBack_chain _ (legChainOne_readsAt Cat ws lg hlo _ v) _ hl))

/-- **The sites of the comparison at one node send occurrences to occurrences** when those of the earlier nodes do,
the leg pieces of the node carry one variable at most, and the island sites of a detached tree send occurrences to
occurrences. -/
theorem pairNodeSites_occs (r : Record) (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
    (isl : CExpr P.R.signature → CExpr P.R.signature → List (Option ℕ) × List (Option (Fin d)))
    (legs : ℕ → Option (List Item × List Item)) (envProgram envV : ℕ → Option (CExpr P.R.signature))
    (envS : ℕ → Option (List (Option ℕ) × List (Option (Fin d))))
    (hinv : ∀ j c c' sx, envProgram j = some c → envV j = some c' → envS j = some sx → PairOccs c c' sx)
    (i : ℕ) (e : ENode) (hlo : ∀ j o a, LegOne (leg i j o a))
    (hdet : ∀ t w, e = .detached t w → ∀ c c'', Cat.nodePlus r.program leg K legs envProgram i e = some c →
      evalNode Cat Ev K leg r legs envV i e = some c'' → PairOccs c c'' (isl c c''))
    {c c' : CExpr P.R.signature} {sx : List (Option ℕ) × List (Option (Fin d))}
    (hc : Cat.nodePlus r.program leg K legs envProgram i e = some c)
    (hc' : evalNode Cat Ev K leg r legs envV i e = some c')
    (hs : pairNodeSites Cat leg r.program isl legs envS (some c) (some c') i e = some sx) :
    PairOccs c c' sx := by
  cases e with
  | fixed t sl gl =>
      simp only [PlusCatalogue.nodePlus, PlusCatalogue.occSelAt, PlusCatalogue.occAt] at hc
      obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp hc
      simp only [evalNode, evalFixed, hk, Option.map_some, Option.some.injEq] at hc'
      subst hc'
      simp only [pairNodeSites, hk, Option.map_some, Option.some.injEq] at hs
      subst hs
      exact occsBack_fixed Cat r.program (leg i 0) (hlo 0) k _ _
  | fixedMap t sl gl =>
      simp only [PlusCatalogue.nodePlus, PlusCatalogue.occSelAt, PlusCatalogue.occAt] at hc
      obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp hc
      simp only [evalNode, evalFixed, hk, Option.map_some, Option.some.injEq] at hc'
      subst hc'
      simp only [pairNodeSites, hk, Option.map_some, Option.some.injEq] at hs
      subst hs
      exact occsBack_fixed Cat r.program (leg i 0) (hlo 0) k _ _
  | detached t w =>
      simp only [pairNodeSites, Option.bind_some, Option.map_some, Option.some.injEq] at hs
      subst hs
      exact hdet t w rfl c c' hc hc'
  | cup p =>
      simp only [PlusCatalogue.nodePlus, Option.some.injEq] at hc
      simp only [evalNode, PlusCatalogue.nodePlus, Option.some.injEq] at hc'
      subst hc hc'
      simp only [pairNodeSites, Option.some.injEq] at hs
      subst hs
      exact occsBack_nil
  | ident p =>
      simp only [PlusCatalogue.nodePlus, Option.some.injEq] at hc
      simp only [evalNode, PlusCatalogue.nodePlus, Option.some.injEq] at hc'
      subst hc hc'
      simp only [pairNodeSites, Option.some.injEq] at hs
      subst hs
      exact occsBack_nil
  | transport p w inv =>
      have hcc : c' = c := by
        have : evalNode Cat Ev K leg r legs envV i (.transport p w inv) =
            Cat.nodePlus r.program leg K legs envProgram i (.transport p w inv) := rfl
        rw [this, hc] at hc'; exact (Option.some.inj hc').symm
      subst hcc
      simp only [pairNodeSites, Option.some.injEq] at hs
      subst hs
      have h1 : (CExpr.varKinds c').length = 1 := by
        simp only [PlusCatalogue.nodePlus] at hc
        split at hc
        · split_ifs at hc <;> cases hc <;> simp [CExpr.varKinds]
        · split_ifs at hc <;> cases hc <;> simp [CExpr.varKinds]
        · cases hc
      have := occsBack_reflN (d := d) (CExpr.varKinds c')
      rw [h1] at this
      exact this
  | juxt a b =>
      simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc
      obtain ⟨x, hx, y, hy, rfl⟩ := hc
      simp only [evalNode, PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc'
      obtain ⟨x', hx', y', hy', rfl⟩ := hc'
      simp only [pairNodeSites, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hs
      obtain ⟨xs, hxs, ys, hys, rfl⟩ := hs
      exact occsBack_cat (hinv a x x' xs hx hx' hxs) (hinv b y y' ys hy hy' hys)
  | mtensor a b =>
      simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc
      obtain ⟨x, hx, y, hy, rfl⟩ := hc
      simp only [evalNode, PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc'
      obtain ⟨x', hx', y', hy', rfl⟩ := hc'
      simp only [pairNodeSites, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hs
      obtain ⟨xs, hxs, ys, hys, rfl⟩ := hs
      exact occsBack_cat (hinv a x x' xs hx hx' hxs) (hinv b y y' ys hy hy' hys)
  | apply m a =>
      simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc
      obtain ⟨x, hx, y, hy, rfl⟩ := hc
      simp only [evalNode, PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc'
      obtain ⟨x', hx', y', hy', rfl⟩ := hc'
      simp only [pairNodeSites, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hs
      obtain ⟨xs, hxs, ys, hys, rfl⟩ := hs
      exact occsBack_cat (hinv a x x' xs hx hx' hxs) (hinv m y y' ys hy hy' hys)
  | mcomp a b =>
      simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc
      obtain ⟨x, hx, y, hy, rfl⟩ := hc
      simp only [evalNode, PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc'
      obtain ⟨x', hx', y', hy', rfl⟩ := hc'
      simp only [pairNodeSites, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hs
      obtain ⟨xs, hxs, ys, hys, rfl⟩ := hs
      exact occsBack_cat (hinv a x x' xs hx hx' hxs) (hinv b y y' ys hy hy' hys)
  | scalar _ a =>
      simp only [PlusCatalogue.nodePlus] at hc
      simp only [evalNode, PlusCatalogue.nodePlus] at hc'
      simp only [pairNodeSites] at hs
      exact hinv a c c' sx hc hc' hs
  | placeCup p a n =>
      simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc
      obtain ⟨x, hx, la, hla, cc, hcc, rfl⟩ := hc
      simp only [evalNode, PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc'
      obtain ⟨x', hx', la', hla', cc', hcc', rfl⟩ := hc'
      simp only [pairNodeSites] at hs
      exact occsBack_congr (hinv a x x' sx hx hx' hs) (by simp [CExpr.varKinds]) (by simp [CExpr.varKinds])
  | close a n p =>
      simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc
      obtain ⟨x, hx, la, hla, cc, hcc, dd, hdd, rfl⟩ := hc
      simp only [evalNode, PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc'
      obtain ⟨x', hx', la', hla', cc', hcc', dd', hdd', rfl⟩ := hc'
      simp only [pairNodeSites] at hs
      exact occsBack_congr (hinv a x x' sx hx hx' hs) (by simp [CExpr.varKinds]) (by simp [CExpr.varKinds])
  | rotate a n =>
      simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc
      obtain ⟨x, hx, la, hla, cc, hcc, rfl⟩ := hc
      simp only [evalNode, PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc'
      obtain ⟨x', hx', la', hla', cc', hcc', rfl⟩ := hc'
      simp only [pairNodeSites] at hs
      exact occsBack_congr (hinv a x x' sx hx hx' hs) (by simp [CExpr.varKinds]) (by simp [CExpr.varKinds])
  | bend a n =>
      simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc
      obtain ⟨x, hx, la, hla, cc, hcc, rfl⟩ := hc
      simp only [evalNode, PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc'
      obtain ⟨x', hx', la', hla', cc', hcc', rfl⟩ := hc'
      simp only [pairNodeSites] at hs
      exact occsBack_congr (hinv a x x' sx hx hx' hs) (by simp [CExpr.varKinds]) (by simp [CExpr.varKinds])
  | rotMap tR tL j k =>
      simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc
      obtain ⟨xR, hR, xL, hL, xJ, hJ, lR, hlR, lL, hlL, lJ, hlJ, cJ, hcJ, cR, hcR, cL, hc_l, cLt, hcLt, cRt, hcRt,
        rfl⟩ := hc
      simp only [evalNode, PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc'
      obtain ⟨xR', hR', xL', hL', xJ', hJ', lR', hlR', lL', hlL', lJ', hlJ', cJ', hcJ', cR', hcR', cL', hcL',
        cLt', hcLt', cRt', hcRt', rfl⟩ := hc'
      rw [hlR] at hlR'; cases hlR'
      rw [hlL] at hlL'; cases hlL'
      rw [hlJ] at hlJ'; cases hlJ'
      rw [hcJ] at hcJ'; cases hcJ'
      rw [hcR] at hcR'; cases hcR'
      rw [hc_l] at hcL'; cases hcL'
      rw [hcLt] at hcLt'; cases hcLt'
      rw [hcRt] at hcRt'; cases hcRt'
      simp only [pairNodeSites, hlR, hlL, hlJ, hcJ, hcR, hc_l, hcLt, hcRt, Option.bind_some, Option.bind_eq_some_iff,
        Option.map_eq_some_iff] at hs
      obtain ⟨xLs, hxLs, xRs, hxRs, xJs, hxJs, rfl⟩ := hs
      have side : ∀ (t : ℕ) (wires tgt : List Item) {y y' : CExpr P.R.signature}
          {xs : List (Option ℕ) × List (Option (Fin d))}, envProgram t = some y → envV t = some y' →
          rotSideSites Cat r.program (dualPorts (Cat.ports r.program cJ.1)) (cJ.1.all (itemIsNode r.program)) wires
            tgt (envS t) = some xs →
          PairOccs
            (Cat.sideE r.program (dualPorts (Cat.ports r.program cJ.1)) (cJ.1.all (itemIsNode r.program)) wires tgt y)
            (Cat.sideE r.program (dualPorts (Cat.ports r.program cJ.1)) (cJ.1.all (itemIsNode r.program)) wires tgt
              y') xs := by
        intro t wires tgt y y' xs hy hy' h1
        rw [sideE_eq_getD, sideE_eq_getD]
        unfold rotSideSites at h1
        cases hsc : Cat.sideConst r.program (dualPorts (Cat.ports r.program cJ.1)) (cJ.1.all (itemIsNode r.program))
            wires tgt with
        | none =>
            rw [hsc] at h1
            simp only [Option.getD_none]
            exact hinv t y y' xs hy hy' h1
        | some c0 =>
            rw [hsc, Option.some.injEq] at h1
            subst h1
            simp only [Option.getD_some]
            exact occsBack_reflN _
      have hhL := side tL _ _ hL hL' hxLs
      have hhR := side tR _ _ hR hR' hxRs
      have hhJ := hinv j xJ xJ' xJs hJ hJ' hxJs
      exact occsBack_congr (occsBack_cat (occsBack_cat hhL hhR) hhJ) (by simp [CExpr.varKinds])
        (by simp [CExpr.varKinds])

/-- **The sites of the comparison along the expressions of a record send occurrences to occurrences** at every node,
when every node satisfies the hypotheses of `pairNodeSites_occs`. -/
theorem jointFrom_occs (r : Record) (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
    (isl : CExpr P.R.signature → CExpr P.R.signature → List (Option ℕ) × List (Option (Fin d)))
    (legs : ℕ → Option (List Item × List Item)) (hlo : ∀ i j o a, LegOne (leg i j o a))
    (hdet : ∀ i t w env env' c c'', r.exprs.getD i (.cup 0) = .detached t w →
      Cat.nodePlus r.program leg K legs env i (.detached t w) = some c →
      evalNode Cat Ev K leg r legs env' i (.detached t w) = some c'' → PairOccs c c'' (isl c c'')) :
    ∀ (es : List ENode) (i : ℕ) acc, es = r.exprs.drop i → acc.1.length = acc.2.2.length →
      acc.2.1.length = acc.2.2.length →
      (∀ j c c' sx, acc.1.getD j none = some c → acc.2.1.getD j none = some c' → acc.2.2.getD j none = some sx →
        PairOccs c c' sx) →
      ∀ j c c' sx, (jointFrom Cat Ev K leg isl r legs i acc es).1.getD j none = some c →
        (jointFrom Cat Ev K leg isl r legs i acc es).2.1.getD j none = some c' →
        (jointFrom Cat Ev K leg isl r legs i acc es).2.2.getD j none = some sx → PairOccs c c' sx
  | [], _, _, _, _, _, hinv => hinv
  | e :: rest, i, acc, hl, hn1, hn2, hinv => by
      have he : r.exprs.getD i (.cup 0) = e := by
        have h0 : (r.exprs.drop i)[0]? = some e := by rw [← hl]; rfl
        rw [List.getElem?_drop, Nat.add_zero] at h0
        simp [List.getD_eq_getElem?_getD, h0]
      have hrest : rest = r.exprs.drop (i + 1) := by rw [← List.drop_drop, ← hl]; rfl
      simp only [jointFrom]
      refine jointFrom_occs r leg isl legs hlo hdet rest (i + 1) _ hrest (by simp [hn1]) (by simp [hn2]) ?_
      intro j c c' sx hc hc' hs
      simp only at hc hc' hs
      rw [getD_append_last] at hc hc' hs
      by_cases hj : j < acc.1.length
      · rw [if_pos hj] at hc
        rw [if_pos (by omega)] at hc' hs
        exact hinv j c c' sx hc hc' hs
      · by_cases hj2 : j = acc.1.length
        · rw [if_neg hj, if_pos hj2] at hc
          rw [if_neg (by omega), if_pos (by omega)] at hc' hs
          rw [hc, hc'] at hs
          refine pairNodeSites_occs Cat Ev K r leg isl legs _ _ _ hinv i e (hlo i) ?_ hc hc' hs
          intro t w htw c₁ c₃ h₁ h₃
          subst htw
          exact hdet i t w _ _ c₁ c₃ he h₁ h₃
        · rw [if_neg hj, if_neg hj2] at hc
          cases hc

/-- **The sites of the comparison of `D⁺` with its evaluation send occurrences to occurrences** at the root of a
record, when the island sites of every detached tree do. -/
theorem pairOccs_siteFrom (r : Record) (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
    (isl : CExpr P.R.signature → CExpr P.R.signature → List (Option ℕ) × List (Option (Fin d)))
    (X : CompressedExpansion P.R.signature) (wsP : WordProgram) (L : ℕ → Prop)
    (legs : ℕ → Option (List Item × List Item)) (hlo : ∀ i j o a, LegOne (leg i j o a))
    (hdet : ∀ i t w env c c'', r.exprs.getD i (.cup 0) = .detached t w →
      Cat.nodePlus r.program leg K legs env i (.detached t w) = some c →
      evalIsland Cat Ev K leg r i t w = some c'' → PairOccs c c'' (isl c c''))
    {c c' : CExpr P.R.signature}
    (hc : (Cat.plusFrom r.program leg K legs 0 [] r.exprs).getD r.rootNode none = some c)
    (hc' : (evalFrom Cat Ev K leg r legs 0 [] r.exprs).getD r.rootNode none = some c')
    (hE : (CExpr.expandVars X wsP c).isSome) :
    PairOccs c c' (siteFrom X wsP L isl c c') := by
  have h1 := siteFrom_root Cat Ev K leg isl X wsP L r legs hc hc' hE
  refine jointFrom_occs Cat Ev K r leg isl legs hlo ?_ r.exprs 0 ([], [], []) (by simp) rfl rfl
    (fun j c c' sx h => by simp at h) r.rootNode c c' _ ?_ ?_ h1
  · intro i t w env env' c₁ c₃ hi h₁ h₃
    simp only [evalNode] at h₃
    exact hdet i t w env c₁ c₃ hi h₁ h₃
  · rw [jointFrom_fst]; exact hc
  · rw [jointFrom_snd]; exact hc'

end Nodes

/-! ## The private copies of the readers -/

section Copies

variable {n : ℕ} {S : CouponSignature n} {d : ℕ}

/-- **A reader variable of the private expression is the private copy of a reader variable of the public one or an
added variable**, under separate sites sending occurrences to occurrences. -/
theorem privVarOf_or_added_of_occs {c c' : CExpr S} {s : List (Option ℕ) × List (Option (Fin d))}
    (hO : PairOccs c c' s) (hS : SitesSeparate s) {x : ℕ × ℕ} {v : ℕ} (hv : (x, v) ∈ varLetters c' 0 0) :
    (∃ (u : ℕ) (b : Fin n), (CExpr.varKinds c)[u]? = some (some b) ∧ v = Record.privVarOf s.1 u) ∨
      s.1[v]? = some none := by
  obtain ⟨-, a, ha⟩ := varKinds_of_mem_varLetters c' 0 0 x v hv
  rw [Nat.sub_zero] at ha
  have hvl : v < s.1.length := by rw [hO.2.1]; exact (List.getElem?_eq_some_iff.mp ha).1
  cases hsv : s.1[v]? with
  | none => rw [List.getElem?_eq_none_iff] at hsv; omega
  | some o =>
      cases o with
      | none => exact Or.inr rfl
      | some u =>
          left
          have hub : u < (CExpr.varKinds c).length := hO.2.2.1 _ (List.mem_of_getElem? hsv) u rfl
          cases hk : (CExpr.varKinds c)[u]'hub with
          | none =>
              have h1 : (CExpr.varKinds c)[u]? = some none := by rw [List.getElem?_eq_getElem hub, hk]
              have := hO.2.2.2 v u hsv h1
              rw [ha] at this
              cases this
          | some b =>
              exact ⟨u, b, by rw [List.getElem?_eq_getElem hub, hk], (privVarOf_of_separate hS hsv).symm⟩

end Copies

end SymPlGH.Paper.Section14Record

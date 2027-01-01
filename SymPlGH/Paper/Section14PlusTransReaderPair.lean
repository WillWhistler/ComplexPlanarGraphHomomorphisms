module

public import SymPlGH.Paper.Section14PlusTextDiscLiftsE2
public import SymPlGH.Paper.Section14PlusDiscKindKeys
public import SymPlGH.Even.Direct.Route.RouteCapRows

/-!
# Readers of the two orientations of a current correspond under the lifts (Lemma 14.36, with (NR4))

The two orientations `(N, false)` and `(N, true)` of a current of a bank have permutation one
(`plusSigma_bankCurrent`), the same number of readers (`plusRD_readerCount_dualLetter`) and, at every lift, typed
letters of one sort (the dual typed letter, `routeLifted_lo_dual`, of the same sort, `letterSort_dual`). The readers
of the typed datum read the slots of their sort in order. So at a keyed pair of variables whose texts read a current
in the two orientations, the reader `i` of `(N, false)` at the lift of the node of `T`, moved by the permutation of
the lifts, reads the slot of the reader `i` of
`(N, true)` at the lift of the node of `D` (`readerPairOK_of_bank`, `ReaderPairOK`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.MovingNames
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.Decorations SymPlGH.Paper.Section14RecordKit
  SymPlGH.Paper.WireSystemRoute

attribute [local instance] Classical.propDecidable

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  {X : RouteEntrance D DL DR C} [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {R : RouteTyping} {ex : List PlusKey}

set_option quotPrecheck false
set_option hygiene false

/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X R ex)

/-- The readers of the typed letters at the lifts. -/
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X R ex (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) l a

variable (X R ex) in
/-- **A current of a bank and its dual have permutation one.** -/
theorem plusSigma_bankCurrent {N : ℕ} (hN : N ∈ (routeLetters X).bankLetterList) (o : Bool) :
    (𝐓𝐋𝐔).σ (plusLo X R ex (N, o)) = 1 := by
  rw [routeLifted_σ_lo_canon (plusTD X R ex) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
    (routePerm X) (plusCore X R ex)]
  have hc : canonLetter (routeKeyData X R).names (N, o) = (N, o) :=
    Prod.ext (canonName_of_mem (routeNames_old X R _ (routeBankLetter_old X R hN))) rfl
  rw [hc]
  cases o with
  | false =>
      have := routeBank_canonPerm X R N hN
      rwa [show canonLetter (routeKeyData X R).names (N, false) = (N, false) from
        Prod.ext (canonName_of_mem (routeNames_old X R _ (routeBankLetter_old X R hN))) rfl] at this
  | true =>
      have h1 := routeBank_canonPerm X R N hN
      rw [show canonLetter (routeKeyData X R).names (N, false) = (N, false) from
        Prod.ext (canonName_of_mem (routeNames_old X R _ (routeBankLetter_old X R hN))) rfl] at h1
      have h2 := tablePerm_dual D DL DR C X.fixed X.finite (N, false)
      simp only [Bool.not_false] at h2
      show tablePerm D DL DR C X.fixed X.finite (N, true) = 1
      rw [h2, h1, inv_one]

variable (X R ex) in
set_option maxHeartbeats 2000000 in
/-- **A letter and its dual have the same number of readers.** -/
theorem plusRD_readerCount_dualLetter (y : Letter) :
    (plusRD X R ex).readerCount (plusLo X R ex y) = (plusRD X R ex).readerCount (plusLo X R ex (dualLetter y)) := by
  have hd : plusLo X R ex (dualLetter y) = (plusRD X R ex).dual (plusLo X R ex y) :=
    (plusCore X R ex).lo_dual_datum (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K) y
  rw [hd]
  exact congrArg (plusRD X R ex).slots ((plusCore X R ex).letterSort_dual (plusLo X R ex y))

variable (X R ex) in
/-- **The reader of a typed letter reads its slot of the sort of the letter**, in order. -/
theorem plusTD_readerSlot_val (b : Fin (plusTDatum X R ex).letters) (i : Fin ((plusTDatum X R ex).readerCount b)) :
    ((plusTDatum X R ex).readerSlot b i).val = i.val := rfl

/-- Two readers of typed letters of one sort with the same index read the same slot. -/
theorem plusTD_reader_sigma_eq {b b' : Fin (plusTDatum X R ex).letters}
    (hs : (plusTDatum X R ex).letterSort b = (plusTDatum X R ex).letterSort b')
    (i : Fin ((plusTDatum X R ex).readerCount b)) (j : Fin ((plusTDatum X R ex).readerCount b'))
    (hij : i.val = j.val) :
    (⟨(plusTDatum X R ex).letterSort b, (plusTDatum X R ex).readerSlot b i⟩ :
        Σ s, Fin ((plusTDatum X R ex).slots s)) =
      ⟨(plusTDatum X R ex).letterSort b', (plusTDatum X R ex).readerSlot b' j⟩ := by
  refine Sigma.ext hs ?_
  refine (Fin.heq_ext_iff (congrArg (plusTDatum X R ex).slots hs)).mpr ?_
  rw [plusTD_readerSlot_val, plusTD_readerSlot_val]
  exact hij

variable {wsT wsD : WordProgram} {cT cD : CExpr (plusRD X R ex).signature}
  {ET ED : Expr (plusRD X R ex).signature [] []} {psT psD : List ℕ}
  {hT : CExpr.expandVars (plusX X R ex) wsT cT = some (⟨[], [], ET⟩, psT)}
  {hD : CExpr.expandVars (plusX X R ex) wsD cD = some (⟨[], [], ED⟩, psD)}
  {keysT keysD : List PlusVarKey}

/-- **At a keyed pair of readers of a current of a bank, `(N, false)` in `T` and `(N, true)` in `D`, the readers
correspond under the permutations of the lifts** (`ReaderPairOK`). -/
theorem readerPairOK_of_bank {v : Fin psD.length} {v' : Fin psT.length}
    (hv : keyVarMap (psT := psT) keysT keysD v = some v') {N : ℕ} (hN : N ∈ (routeLetters X).bankLetterList)
    (hd : (Expr.kindIdx ED)[psD.get v]? = some (plusLo X R ex (N, true)).succ)
    (ht : (Expr.kindIdx ET)[psT.get v']? = some (plusLo X R ex (N, false)).succ) :
    ReaderPairOK hT hD keysT keysD v v' := by
  have σT := plusSigma_bankCurrent X R ex hN false
  have σD := plusSigma_bankCurrent X R ex hN true
  set lT := coordLift (𝐓𝐋𝐔).σ 1 ET (psT.get v') with hlT
  set lD := coordLift (𝐓𝐋𝐔).σ 1 ED (psD.get v) with hlD
  have hLT : leftLift (𝐓𝐋𝐔).σ [plusLo X R ex (N, false)] lT = lT := by simp [leftLift, wordPerm_cons, σT]
  have hLD : leftLift (𝐓𝐋𝐔).σ [plusLo X R ex (N, true)] lD = lD := by simp [leftLift, wordPerm_cons, σD]
  have hLT' : leftLift (𝐓𝐋𝐔).σ [plusLo X R ex (N, false)] lD = lD := by simp [leftLift, wordPerm_cons, σT]
  have hcount : (plusTDatum X R ex).readerCount
        ((𝐓𝐋𝐔).lo (leftLift (𝐓𝐋𝐔).σ [plusLo X R ex (N, true)] lD) (plusLo X R ex (N, true))) =
      (plusTDatum X R ex).readerCount
        ((𝐓𝐋𝐔).lo (leftLift (𝐓𝐋𝐔).σ [plusLo X R ex (N, false)] lT) (plusLo X R ex (N, false))) :=
    ((𝐡𝐫) _ _).trans ((plusRD_readerCount_dualLetter X R ex (N, false)).symm.trans ((𝐡𝐫) _ _).symm)
  refine ⟨plusLo X R ex (N, true), plusLo X R ex (N, false), hd, ht, hcount, fun i k => ?_⟩
  have hcn := coordCoupon_of_kindIdx_reader ED (psD.get v) _ hd
  rw [keySlotPerm_of_reader hv hcn k]
  have hlift : (leftLift (𝐓𝐋𝐔).σ [plusLo X R ex (N, false)] lD)⁻¹ *
      leftLift (𝐓𝐋𝐔).σ [plusLo X R ex (N, false)] lT = lD⁻¹ * lT := by
    simp only [leftLift]
    group
  have hN4 := SymPlGH.Paper.Names.names_N4 (plusSlotTwist X R ex)
    (leftLift (𝐓𝐋𝐔).σ [plusLo X R ex (N, false)] lT) (leftLift (𝐓𝐋𝐔).σ [plusLo X R ex (N, false)] lD)
    (plusLo X R ex (N, false)) i
  rw [hlift] at hN4
  unfold RecordDatum.globalSlot
  erw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
  congr 1
  rw [hN4]
  apply plusTD_reader_sigma_eq
  · rw [hLT', hLD]
    have hdual := routeLifted_lo_dual (plusTD X R ex) (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X R ex)
      (fun x => tablePerm_dual D DL DR C X.fixed X.finite x) lD (N, false)
    rw [σT, one_mul] at hdual
    show _ = (plusTDatum X R ex).letterSort ((𝐓𝐋𝐔).lo lD (plusLo X R ex (dualLetter (N, false))))
    rw [hdual]
    exact (plusTD X R ex).letterSort_dual _
  · simp


/-- **The currents of the keyed pairs off the legs**: at every keyed pair of variables whose key is at no leg and at no
local tensor, `D` reads a current `N` of a bank dualized and `T` reads it undualized (the kind indices). -/
def TransCurrentsMatch (keysT keysD : List PlusVarKey) : Prop :=
  ∀ (v : Fin psD.length) (v' : Fin psT.length) (key : PlusVarKey), keyVarMap (psT := psT) keysT keysD v = some v' →
    keysD[v.val]? = some key → ¬ key.AtLeg →
    ∃ N ∈ (routeLetters X).bankLetterList, (Expr.kindIdx ED)[psD.get v]? = some (plusLo X R ex (N, true)).succ ∧
      (Expr.kindIdx ET)[psT.get v']? = some (plusLo X R ex (N, false)).succ

set_option maxHeartbeats 2000000 in
/-- **Every keyed pair of variables has the same kind index or corresponding readers**: at a leg or a local tensor the
same kind index (`kindIdx_eq_of_keyVarMap`), elsewhere readers of the two orientations of a current of a bank
(`readerPairOK_of_bank`). -/
theorem keyedPair_ok {Cat : PlusCatalogue (plusDataAt X R ex)} {K : RecordKit} {r : Record}
    {legT legD : ℕ → ℕ → ℕ → Letter → CExpr (plusRD X R ex).signature}
    (hkT : Keyed Cat K r legT cT keysT) (hkD : Keyed Cat K r legD cD keysD)
    (hleg : ∀ i j u v, Record.legWords Cat K r i j = some (u, v) → ∀ o a, legT i j o a = legD i j o a)
    (hone : ∀ i j o a x y, x ∈ plusVarLeaves (legD i j o a) → y ∈ plusVarLeaves (legD i j o a) → x = y)
    (hmatch : TransCurrentsMatch (X := X) (R := R) (ex := ex) (ET := ET) (ED := ED) (psT := psT) (psD := psD)
      keysT keysD) :
    ∀ (v : Fin psD.length) (v' : Fin psT.length), keyVarMap (psT := psT) keysT keysD v = some v' →
      (Expr.kindIdx ED)[psD.get v]? = (Expr.kindIdx ET)[psT.get v']? ∨ ReaderPairOK hT hD keysT keysD v v' := by
  intro v v' hv
  have hk : ∃ key, keysD[v.val]? = some key := by
    unfold keyVarMap at hv
    cases h : keysD[v.val]? with
    | none => rw [h] at hv; cases hv
    | some key => exact ⟨key, rfl⟩
  obtain ⟨key, hkey⟩ := hk
  by_cases hat : key.AtLeg
  · left
    exact kindIdx_eq_of_keyVarMap (P := plusDataAt X R ex) (Cat := Cat) (K := K) (r := r)
      (ET := ⟨[], [], ET⟩) (ED := ⟨[], [], ED⟩) hT hD hkT hkD hleg hone hv
      (fun key' h' => by rw [hkey] at h'; cases h'; exact hat)
  · right
    obtain ⟨N, hN, hd, ht⟩ := hmatch v v' key hv hkey hat
    exact readerPairOK_of_bank hv hN hd ht

end SymPlGH.Paper.Section14Record

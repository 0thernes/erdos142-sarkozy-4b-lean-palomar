module

public import Sarkozy.RecordBinaryTarget
public import Sarkozy.ChainMoments
public import Sarkozy.FastPowerCertificate

@[expose] public section
set_option backward.privateInPublic true

/-!
# Kernel-checked real-power bounds for all record binary growth rows

Integer square-root ladders certify lower bounds for the finitely many powers.
The generated rational endpoints are proposals, and every square comparison,
logarithmic comparison, scale match, and final row sum is checked by the kernel.
-/

namespace Sarkozy

/-- A lower logarithm ladder for the base and an upper logarithm ladder for
the proposed power bound suffice to certify a real-power lower endpoint. -/
theorem rpow_lower_of_square_ladders {n : ℕ} (a b : Fin (n+1) → ℝ) (f : ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (hf : 0 ≤ f)
    (halower : ∀ i : Fin n, (a i.succ)^2 ≤ a i.castSucc)
    (hbupper : ∀ i : Fin n, b i.castSucc ≤ (b i.succ)^2)
    (hend : b (Fin.last n)-1 ≤ f*(1-(a (Fin.last n))⁻¹)) :
    b 0 ≤ (a 0)^f := by
  apply (Real.log_le_log_iff (hb 0) (Real.rpow_pos_of_pos (ha 0) f)).mp
  rw [Real.log_rpow (ha 0)]
  calc
    Real.log (b 0) ≤ (2:ℝ)^n*(b (Fin.last n)-1) :=
      log_upper_of_square_ladder b hb hbupper
    _ ≤ (2:ℝ)^n*(f*(1-(a (Fin.last n))⁻¹)) :=
      mul_le_mul_of_nonneg_left hend (by positivity)
    _ = f*((2:ℝ)^n*(1-(a (Fin.last n))⁻¹)) := by ring
    _ ≤ f*Real.log (a 0) := mul_le_mul_of_nonneg_left
      (log_lower_of_square_ladder a ha halower) hf

/-- An integer-only certificate for a fractional-power lower endpoint.
No large rational exponent is evaluated. -/
theorem rpow_lower_of_integer_ladders {n : ℕ} (D fn fd : ℕ)
    (a b : Fin (n+1) → ℕ) (hD : 0 < D) (hfd : 0 < fd)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (halower : ∀ i : Fin n, (a i.succ)^2 ≤ a i.castSucc*D)
    (hbupper : ∀ i : Fin n, b i.castSucc*D ≤ (b i.succ)^2)
    (hend : ((b (Fin.last n) : ℤ)-D)*a (Fin.last n)*fd ≤
      (fn : ℤ)*D*((a (Fin.last n) : ℤ)-D)) :
    (b 0 : ℝ)/D ≤ ((a 0 : ℝ)/D)^((fn : ℝ)/fd) := by
  have hDR : (0:ℝ) < D := by exact_mod_cast hD
  have hfdR : (0:ℝ) < fd := by exact_mod_cast hfd
  have haR (i) : (0:ℝ) < a i := by exact_mod_cast ha i
  have hbR (i) : (0:ℝ) < b i := by exact_mod_cast hb i
  apply rpow_lower_of_square_ladders (fun i => (a i:ℝ)/D) (fun i => (b i:ℝ)/D)
    ((fn:ℝ)/fd) (fun i => div_pos (haR i) hDR) (fun i => div_pos (hbR i) hDR)
    (by positivity)
  · intro i
    rw [div_pow]
    apply (div_le_div_iff₀ (by positivity) hDR).mpr
    have h : (a i.succ:ℝ)^2 ≤ (a i.castSucc:ℝ)*D := by exact_mod_cast halower i
    convert mul_le_mul_of_nonneg_right h hDR.le using 1 <;> ring
  · intro i
    rw [div_pow]
    apply (div_le_div_iff₀ hDR (by positivity)).mpr
    have h : (b i.castSucc:ℝ)*D ≤ (b i.succ:ℝ)^2 := by exact_mod_cast hbupper i
    convert mul_le_mul_of_nonneg_right h hDR.le using 1 <;> ring
  · rw [inv_div, div_sub_one (ne_of_gt hDR), one_sub_div (ne_of_gt (haR _)),
      div_mul_div_comm]
    apply (div_le_div_iff₀ hDR (mul_pos hfdR (haR _))).mpr
    have h : ((b (Fin.last n):ℝ)-D)*a (Fin.last n)*fd ≤
        (fn:ℝ)*D*((a (Fin.last n):ℝ)-D) := by exact_mod_cast hend
    nlinarith

-- BEGIN GENERATED BINARY POWER CERTIFICATES
namespace RecordBinary

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

-- 73 distinct scales from BinaryData.lean, rounded down to denominator 10^30,
-- with 4096th-root endpoint certificates for power f_8 = 1549215518965571548218437/10^25.
private def rowScaleNumerator : Fin 73 → ℕ :=
  ![68556480836000000000000000000, 68556832574000000000000000000, 69070461809000000000000000000,
    92210133055138464412433254855, 92210133055169642702458359749, 98033074932000000000000000000,
    111908667398911839871689852502, 112747027616616790981170201396, 117957566590286836318951686794,
    119144319871836682077199999828, 156742643127140595786426965150, 158620310634891431214417763155,
    168628915975495206292916601558, 168880639163000000000000000000, 181741526113403002470477091907,
    192541103754456434260933993851, 198842333122522894811284741642, 203928472360626234987909675351,
    227892398168470146910148701854, 246313047759948763057629760028, 268335810241175267606875349652,
    269242332451683428648825446961, 277703715734903961316155309632, 278944633082797334435852241944,
    285512426884457492647859249731, 287187565932834378356522836410, 288673268368134026895873327324,
    290877221939576072529842727810, 296263247993794159469460712554, 296962690492652059963123805735,
    298741235783972074292388387094, 308813840456529948917585242966, 310411421721339325141617835688,
    311685742792158718485108144481, 312421517987819788449157689320, 316461967681368002735346772785,
    316800252387129088209486793376, 324083847705500431428354480607, 342610912844350910066600959250,
    344401244962514399516065428541, 345023880972272451955064276174, 382301974116684406880242573585,
    426958422295756943424459940811, 447826336359622938963858724808, 453306537842324933167365482818,
    454142411399946594013874887830, 480828952638254578186604396141, 483129090507401998212335199229,
    502734626425015220656126196177, 506500196258815101032608215501, 548280202929106684897107127757,
    557288595826250250312270834452, 614643724156791336654679258405, 619247717524307923841165522393,
    999993354871882156856245897824, 999994062015429760379580213124, 999994775770800000000000000000,
    999995259333633672341573150078, 999995982087736827729259451676, 999997330610718494039959977814,
    999997522927052132556961814992, 999997790508864535937165861167, 999997828849788194229361975507,
    999998289226000000000000000000, 999998304351000000000000000000, 999998470116769331967315565254,
    999998866946000000000000000000, 999998984435600000000000000000, 999999218778118300772716370537,
    999999230545000000000000000000, 999999414986000000000000000000, 999999805951470958490122233221,
    999999906369000000000000000000]

private def rowLowerNumerator : Fin 73 → ℕ :=
  ![660205031457207364918111760360, 660205556216938382632779887221, 660969425965363374983485230126,
    691228922556479005992791626736, 691228922556515214230218941298, 697817540521670791612797994833,
    712276296800265239302644791951, 713100352705059363995679336633, 718108919536516625459097498441,
    719223465597589848600884152989, 750442025128989723471840307660, 751827736528451286821196814583,
    758988355917516505316737213585, 759163769960901712598732147205, 767844876677244188707487578578,
    774742291183671201732228991228, 778617037212998168221088707098, 781669631101434357028249666090,
    795240536922102240859851934711, 804874718947124234243884435532, 815624020417766721888309658286,
    816050288252221512837677462072, 819971602495017095812508155070, 820538172128904999455603005546,
    823501856543854363568466807011, 824248525599867880043829219960, 824907682596682505660616475385,
    825880242430423230090038758595, 828231038121605405556303489306, 828533663087201593925282444444,
    829300474632555505391311258911, 833571830085900473905221902449, 834238442990969140997323949252,
    834768095595331654078509868242, 835073076822748911185970638539, 836737118325845393486907140605,
    836875623384928864684885951816, 839827870244071964772790189973, 847092192071881735230999960543,
    847776447139296054985797116121, 848013710780726559091587545631, 861600164507271473438445658279,
    876473442282153995943375111808, 882976941867368274105800355572, 884642322396650444274432397489,
    884894839053491406358150652719, 892757468103486737072186211931, 893417754638188810774905536891,
    898940491851530695872522923417, 899980326615298186768943323777, 911099634268823426938641853012,
    913402810740761325068289240260, 927370372683090869551163074131, 928443140845589031968370175699,
    999998970523548836532574792920, 999999080075907119600885141407, 999999190652518283470772491769,
    999999265567138348055301241975, 999999377537740034256148426003, 999999586453603444876741771707,
    999999616247613096746614458911, 999999657701884823704831686133, 999999663641731212609621677279,
    999999734964045389349363280385, 999999737307237234452164011082, 999999762987962471308704580060,
    999999824465431898492661341497, 999999842667119587067043155592, 999999878971853760586720144671,
    999999880794798528847444087940, 999999909368700835510744035500, 999999969937698272743297812057,
    999999985494539600497251889093]

private def rowRootLow : Fin 73 → ℕ :=
  ![0xc9d0f8c597ca4bd3d5033f446, 0xc9d0f8c9d587b6ec167a6289b, 0xc9d110e3f4c221aad5c7d6e69,
    0xc9d4b5f0690cab9a393727739, 0xc9d4b5f0690cb04ac69fd2e8e, 0xc9d57bafa300c975c0a865d36,
    0xc9d7272ff9139b441074dc98c, 0xc9d73f4a6120f01f44b7e6554, 0xc9d7d13152d34df16350b96b7,
    0xc9d7f185915e99793258d2477, 0xc9db674df246468b34df95c97, 0xc9db8dc3ab7cdcf10a31e2b3a,
    0xc9dc536225414f0ad511bb61c, 0xc9dc58337975521329f531bf7, 0xc9dd453f2e1ad0b041794b4e6,
    0xc9ddffaff41332a03fd16143d, 0xc9de67b2ad947cb82d33427ee, 0xc9deb946ae9869d88449ba643,
    0xc9e020238f7bc0e2d6e4325f6, 0xc9e11b3575c6c5c8c7e01b904, 0xc9e22fd25cd9eb85a9c37609e,
    0xc9e23ab73b9d4c903656b9a84, 0xc9e29eaa874c3d200e7b91b38, 0xc9e2ad11650ff1022ee716667,
    0xc9e2f83dcbcd94dc5a8e3693d, 0xc9e30b2350a215ee1350b726f, 0xc9e31bce39dc63d0765690d82,
    0xc9e3345fab91a745d4eff0b52, 0xc9e36fa3894a5fe9fa884141d, 0xc9e37741881796357057534f3,
    0xc9e38a8b61136af30abdaa88b, 0xc9e3f5a96e0c3c39126c1b85d, 0xc9e406546aa33d143124a8959,
    0xc9e413904b6c0a00f72abe95b, 0xc9e41b2e1b8fec152c58e06b2, 0xc9e444b03086f9f56b51d3340,
    0xc9e44823b0e18034908142385, 0xc9e49190f4e31d7ae9c32129d, 0xc9e5452635cc1e9a8c71f6464,
    0xc9e555fc4f0bce78d3bc8d5d9, 0xc9e55bd2035fc9486a1b622f2, 0xc9e6a73f6b82f9f5a5d39842d,
    0xc9e80c22ab361c9fdbe802e7c, 0xc9e8a64ad43ca07cc586e6e5e, 0xc9e8cd95ec3c492cd6e3e0aee,
    0xc9e8d389808843e76a262bf0d, 0xc9e98c0160f1d095bd337df9c, 0xc9e99b6c37fa076971fec9917,
    0xc9ea1bee975a19bdaec88c492, 0xc9ea340a32f10863a8965c619, 0xc9eb341bbd987e82918045bc9,
    0xc9eb68c226677f3637ecae859, 0xc9eca53dcd04b864b7a226155, 0xc9ecbd59fc32ea3a4eaf880a5,
    0xc9f2c9c7853cfe8feb38d8ad6, 0xc9f2c9c81afb9064bf80a3624, 0xc9f2c9c8b220893cef35bf531,
    0xc9f2c9c91886a9104833b14b0, 0xc9f2c9c9b193690f250921bc9, 0xc9f2c9cacf233b6994b49f2ae,
    0xc9f2c9caf7dcbf8c7a39f9881, 0xc9f2c9cb30866bdcaf1066597, 0xc9f2c9cb38a4e43ae743153e5,
    0xc9f2c9cb9a21fc01d1c897c6c, 0xc9f2c9cb9d55e9e7b5faa9673, 0xc9f2c9cbc0701bc9735943681,
    0xc9f2c9cc14784afa11a637c1e, 0xc9f2c9cc2d596c776bbb609ef, 0xc9f2c9cc5ef92b217d4fbbfb1,
    0xc9f2c9cc61770d8b76bc46e67, 0xc9f2c9cc8885a056c1963f311, 0xc9f2c9ccdb4fea4c4aa8f2a60,
    0xc9f2c9ccf0938fa89c9bf6de8]

private def rowRootHigh : Fin 73 → ℕ :=
  ![0xc9ed8c45080c26c6a5982492a, 0xc9ed8c45b05852d6ba28fd7b5, 0xc9ed90021a084167706994677,
    0xc9ee20a20a6e7179d54c022cf, 0xc9ee20a20a6e7233ea86eb194, 0xc9ee3f487a580bed904cbe6bb,
    0xc9ee818b09fb5410f701bce29, 0xc9ee854766342f979ba7d4c26, 0xc9ee9be471dd2e636c290c6de,
    0xc9eea0e72d785fd48ab5b6063, 0xc9ef2a2fad03e0ea3a480dae4, 0xc9ef302592704c2ca7c3e6553,
    0xc9ef4ec60e3178662382aea24, 0xc9ef4f8531e036a4f92e9a51f, 0xc9ef7441c9b29b36ac6ad6870,
    0xc9ef91268faf02cf1d69ec4e1, 0xc9efa14500de4bddf3a0603e7, 0xc9efade974a53e248bf36cef4,
    0xc9efe5866e6abc1324deafe9f, 0xc9f00c6ecd692bcfcb2ec9ed2, 0xc9f0374c527140ad8fbbf8060,
    0xc9f038fc7ec9d2aaee4ea1766, 0xc9f048799456339be9fe2ef29, 0xc9f04ab4e7bcac80507744a84,
    0xc9f0565b0e5796df531c3ca83, 0xc9f05948af7283c7e81442621, 0xc9f05bdde442fbf35b50b8c43,
    0xc9f05fac82d9f0b218da035cf, 0xc9f068db8dfc9dd3000c7739c, 0xc9f06a09ba08b1f097f0f605e,
    0xc9f06d06e59a6ef990a082341, 0xc9f07da035455f4684cdd9d2b, 0xc9f080356a8cd5df5a1f36bca,
    0xc9f0824265e42709cff5e2e0d, 0xc9f0837089e5dc0e1f8967c32, 0xc9f089df24094c6621db842b0,
    0xc9f08a680bf15d9f5468d2093, 0xc9f095c8d50490a9330779706, 0xc9f0b19cb1e6e724b598da6b0,
    0xc9f0b43891bf1d9b0d25bbb24, 0xc9f0b52006f56029d98fdaf8f, 0xc9f0e87b2803fbde64a997999,
    0xc9f11fc7f082db6ab7a57bce3, 0xc9f137aad4fc6152c7a9f6cc9, 0xc9f13dc1757086c40792a105b,
    0xc9f13ead885220dd8350e4717, 0xc9f15b42ad5d321d363447cf7, 0xc9f15da63848904dbd76520ad,
    0xc9f1718fa18202070e7883552, 0xc9f1754be180f68b462780f44, 0xc9f19cf8e12df2d1dd21ad65a,
    0xc9f1a5213b2aa8d8d85d5d6c9, 0xc9f1d62a4ef90a2376b92e13a, 0xc9f1d9e69baf74b7fc1a79d62,
    0xc9f2c9cc2a673fc66d0604cdc, 0xc9f2c9cc419a19a38314da6ab, 0xc9f2c9cc590479b622e462c5f,
    0xc9f2c9cc68e19bb6f87a086c4, 0xc9f2c9cc80978d05066c09d37, 0xc9f2c9ccacd4e88b0f9eb02df,
    0xc9f2c9ccb3240ba6e2555f267, 0xc9f2c9ccbbeb49728b756973c, 0xc9f2c9ccbd2d4967383453c54,
    0xc9f2c9cccc47ada492c6eb259, 0xc9f2c9ccccc6b3f87d533ee33, 0xc9f2c9ccd236dbb71c2ec7b95,
    0xc9f2c9ccdf3b8f2ab93faf970, 0xc9f2c9cce316465e4fdc586df, 0xc9f2c9cceac65bd5f66d27747,
    0xc9f2c9cceb292e478de2523bd, 0xc9f2c9ccf1362cdfc8b3b994e, 0xc9f2c9ccfe09a09e7916414c0,
    0xc9f2c9cd0154f72ab037475cf]

private def rowScale (i : Fin 73) : ℚ := (rowScaleNumerator i : ℚ)/1000000000000000000000000000000
private def rowLower (i : Fin 73) : ℚ := (rowLowerNumerator i : ℚ)/1000000000000000000000000000000

private def rowBranchIndex : Fin 25 → Fin 4 → Fin 73 :=
  ![![56, 0, 56, 0],
    ![22, 50, 51, 21],
    ![20, 37, 20, 37],
    ![28, 32, 26, 40],
    ![30, 31, 25, 39],
    ![42, 46, 42, 46],
    ![55, 11, 54, 10],
    ![60, 4, 57, 3],
    ![72, 0, 72, 0],
    ![67, 0, 67, 0],
    ![23, 24, 23, 24],
    ![18, 44, 35, 41],
    ![16, 48, 16, 48],
    ![15, 49, 15, 49],
    ![58, 13, 61, 12],
    ![36, 52, 36, 52],
    ![33, 53, 33, 53],
    ![29, 34, 27, 38],
    ![43, 45, 43, 45],
    ![19, 17, 14, 47],
    ![62, 8, 68, 6],
    ![64, 0, 69, 1],
    ![59, 5, 70, 5],
    ![66, 9, 71, 7],
    ![65, 2, 63, 2]]

private def rowIndex (s : Fin 25) (r : ℤ) : Fin 73 :=
  rowBranchIndex s ⟨r.toNat%4, Nat.mod_lt _ (by decide)⟩
private def rowCertificate (i : Fin 73) : PowerChecker.EndpointCertificate :=
  ⟨rowScaleNumerator i, rowLowerNumerator i, rowRootLow i, rowRootHigh i⟩

private theorem row_certificates_valid : ∀ i,
    PowerChecker.EndpointValid 1000000000000000000000000000000 1549215518965571548218437 10000000000000000000000000 4095 (rowCertificate i) := by
  decide +kernel

/-- All fractional-power endpoints are proved by exact integer power tests and
the shared logarithm comparison. -/
private theorem row_power_lower (i : Fin 73) :
    (rowLower i : ℝ) ≤ (rowScale i : ℝ)^(componentPowers 8) := by
  have h := PowerChecker.endpoint_valid_sound (row_certificates_valid i)
  change ((rowLowerNumerator i : ℕ) : ℝ)/((1000000000000000000000000000000 : ℕ) : ℝ) ≤
    (((rowScaleNumerator i : ℕ) : ℝ)/((1000000000000000000000000000000 : ℕ) : ℝ))^
      (((1549215518965571548218437 : ℕ) : ℝ)/((10000000000000000000000000 : ℕ) : ℝ)) at h
  have hf : componentPowers 8 = (1549215518965571548218437/10000000000000000000000000:ℝ) := rfl
  rw [hf]
  norm_num only [Nat.cast_ofNat] at h
  norm_num only [rowScale, rowLower, Rat.cast_div, Rat.cast_natCast]
  exact h

private theorem row_scale_rational : ∀ s (r : Fin 4),
    (r:ℤ) ∈ rationalPolicy.branches s →
    rowScale (rowIndex s r) ≤ rationalPolicy.scale s r := by decide +kernel

private theorem row_sum_rational : ∀ s,
    (71506917659268356018613040201410181629/25000000000000000000000000000000000000:ℚ)*rationalVector s ≤
      ∑ r ∈ rationalPolicy.branches s,
        rowLower (rowIndex s r)*rationalVector (rationalPolicy.child s r) := by
  decide +kernel

private theorem row_scale_below (s : Fin 25) (r : ℤ) (hr : r ∈ policy.branches s) :
    (rowScale (rowIndex s r):ℝ) ≤ policy.scale s r := by
  have hb := policy_valid.branch s r hr
  let j : Fin 4 := ⟨r.toNat, by omega⟩
  have hj : (j:ℤ) = r := by dsimp [j]; omega
  have h := row_scale_rational s j
    (by simpa only [hj, policy, RationalBinaryPolicy.toReal] using hr)
  rw [hj] at h
  exact Rat.cast_le.mpr h

/-- The actual record policy's 25 growth inequalities require no hypotheses. -/
theorem rows_verified : Rows := by
  intro s
  have hrat : (((71506917659268356018613040201410181629/25000000000000000000000000000000000000:ℚ)*rationalVector s:ℚ):ℝ) ≤
      ((∑ r ∈ rationalPolicy.branches s,
        rowLower (rowIndex s r)*rationalVector (rationalPolicy.child s r):ℚ):ℝ) :=
    Rat.cast_le.mpr (row_sum_rational s)
  push_cast at hrat
  change growth*vector s ≤ ∑ r ∈ policy.branches s,
    (rowLower (rowIndex s r):ℝ)*vector (policy.child s r) at hrat
  apply hrat.trans
  apply Finset.sum_le_sum
  intro r hr
  apply mul_le_mul_of_nonneg_right _ (vector_pos _).le
  apply (row_power_lower (rowIndex s r)).trans
  apply Real.rpow_le_rpow
  · have hp : ∀ i, 0 ≤ rowScale i := by decide +kernel
    exact Rat.cast_nonneg.mpr (hp _)
  · exact row_scale_below s r hr
  · exact componentPowers_nonneg 8

end RecordBinary

-- END GENERATED BINARY POWER CERTIFICATES

end Sarkozy

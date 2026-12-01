import OddPerfect.CommonIndexCountSteps

/-!
# Common index prime `149` as special prime: a counting certificate (data)

Setting: `N = q ^ a * m ^ 2` odd perfect with `q = 149` and `149` dividing `e + 1` for every
ordinary exponent `e`. The parents of this certificate are the odd prime divisors
`3, 5` of `q + 1` and prime factors of earlier pieces; the prime `149` itself is never a
parent. The certificate has 4 entries and total weight 6. It is checked by
`EqCount.steps` (see `OddPerfect.CommonIndexCountSteps`). The certificate data (parents,
pieces, witnesses, primality certificates) come from a search outside this library and
were verified by an independent exact script before the kernel check here. The search
stopped at this weight: a limit of the search, not a statement about `149`.

Restricted family result; the family is not excluded. No published source was checked;
novelty not verified.
-/

namespace OddPerfect.EqCount

/-- Pratt certificates for the parents of the certificate of `149` as special prime. -/
def rootPc149 : List (ℕ × ℕ × List ℕ) :=
  [(3, 2, [2]),
   (5, 2, [2, 2]),
   (7451, 2, [2, 5, 5, 149])]

/-- The counting certificate of `149` as special prime. -/
def rootCert149 : List (ℕ × ℕ × ℕ) :=
  [(3, 7451, 0),
   (3, 8276036438847737952952641311047659020857896040570012387938630280091, 2),
   (5,
    big [350324616081204267730932,
      39582247903282006548546912894293926707097244777067146515037165954709053039550781],
    0),
   (7451,
    big [82153752458,
      73083421459315910809350130552110494996821254854449463526135825092980534170659080,
      3538443170595432288556636691341032103587743109539370778434311967950450279577419,
      42413311844713129887249860194440658898244115673011276811484045137624781730257561,
      43738584196648129072918600192916150230519332091636573977925449152440309160742923,
      35651334066022465940527754763000353166618305870647480319415443085617124824919328,
      72260100620023696190976882009924805762026658141425862888048166948198828555393304,
      82147666087998441480147064876290251775559900484837174615909938780711264783991301],
    2)]

/-- The Pratt certificates are accepted. -/
theorem rootPc149_ok : Pratt.check rootPc149 = true := by
  decide +kernel

/-- The steps of the certificate are accepted, with the parent shortcut refused. -/
theorem rootCert149_ok : steps 149 rootPc149 (some 149) [] false 1 rootCert149 = true := by
  decide +kernel

/-- The total weight of the certificate. -/
theorem rootCert149_weight : weightOf rootCert149 = 6 := by
  decide +kernel

end OddPerfect.EqCount

#print axioms OddPerfect.EqCount.rootPc149_ok
#print axioms OddPerfect.EqCount.rootCert149_ok
#print axioms OddPerfect.EqCount.rootCert149_weight

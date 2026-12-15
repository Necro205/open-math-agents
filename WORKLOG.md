# Erdős 827 — n 5 ≤ 37

14 Aralık 2026 • codex/erdos827-poor

Hedef genel konumdaki 37 noktadan, oluşturdukları on üçgenin çevrel çember yarıçapları birbirinden farklı olan beş nokta seçmek.

## Seçim

R1.H1 ve R1.H2 kanıtlandı. R2.H1 ve R2.H2 açık. R3.H1 kanıtlandı, R3.H2 gerekçesi geçersiz. Ortak kirişte eşit yarıçap iki tepeyi birbirinin yansıması yapmaz.

Çalışma hedefi `Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H1.R1.H2.R1.H3.R2.H2`. Bu dalda her üst indirgemede diğer hipotezlerin kanıtı depoda. Kardeş H1 dik hiperbol üzerinde yeterli sayıda nokta bulunması durumunu kapatıyor. #267776 ve #273446 daha alt indirgeme önerileri.

## Lean 4.33.1 ile doğrulanan sonuçlar

Dosya: `proofs/Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H1.R1.H2.R1.H3.R2.H2.lean`

- `two_hubs` tek yoğun noktalı sınıfların birlikte yeterli enerjiye ulaşamayacağını gösteriyor. Her noktadaki 630 üçgenin sayısı 12'ye bölündüğünde 6 kalıyor. Dereceleri en yakın 12 katına yuvarlayınca her nokta için en az 6 birim toplam fark doğuyor. Her birimi 10 ile ağırlıklandırınca 37 noktada 2220 birim kazanılıyor. Böylece her yarıçapta en fazla bir yoğun nokta varsa 13 Σ d² ≤ 4193580, yani Σ d² ≤ 322583.
- `heavy_radius` bu hesabı üçgen renklerine uyguluyor. S = Σ d(d−1) ≥ 299274 ise aynı yarıçapta en az iki ayrı noktadan 13'er veya daha fazla üçgen geçiyor.

### Birleştirme ve doğrulama

`.oma/formal-conjectures/SharedDense827.lean` önceki yerel denemedir. @thehalvo'nun #273446 başvurusundaki sayımı (blob 6d2831c73d601944b6e21717cf6d1ec3b8637af3, kaynak atıfları içeride) yukarıdaki sonuçla birleştirir. PR'a dahil edilmemeli. `lake env lean SharedDense827.lean` başarıyla tamamlandı. `RadiusEnergy.shared_dense` yalnızca propext, Classical.choice ve Quot.sound kullanıyor. Temizlenmiş `proofs/` dosyasında kullanılmayan D bağlayıcısını, `single_hub`, `poor_alternative`, `#print` komutlarını ve doğrudan `import Mathlib` satırını kaldırdım. Önceki yardımcı sonuçlar `.oma/formal-conjectures/Profile827Archive.lean` içinde korunuyor.

**Sonuç:** Genel konumda 37 nokta için istenen beşli yoksa iki farklı nokta aynı yarıçapta en az 13'er üçgene katılır. Bu çıkarım için artık 10420 kötü dörtlü durumunu ayrıca incelemek gerekmiyor. Yaprağın varsayımı olan tek noktada iki farklı yoğun yarıçap ile bu sonuç farklıdır.

## Hedef denetimi

Son `proofs/` dosyasını Lean 4.33.1 ile `lake env lean` üzerinden doğruladım. Çıkış kodu 0, hata ve uyarı yok, dosyada `sorry` yok. Bu kontrol yalnızca mevcut lemmaları kapsıyor.

GitHub API ile bu yolun yedi kardeş düğümünün ispatlarını 5412ce70900f üzerinde kontrol ettim. Son kontrolde c0427ab22adf üzerinde ne H2 ne de kök için doğrudan ispat dosyası var.

- `RadiusEnergy.shared_dense` tek başına bir katalog hedefini kapatmıyor. `.oma/formal-conjectures/Profile827Audit.lean` içinde deponun gerçek `#oma_guard` komutu hem H2 hem de kök için tip uyuşmazlığı verdi.
- `RadiusEnergy.close_of_joint_density` tüm H2 varsayımlarını koruyarak eksik adımı `finish` parametresinde topluyor. İki teoremin de aksiyomları yalnızca propext, Classical.choice ve Quot.sound.
- `tools/lint.py --code` geçti. Tam lint tek hata olarak `OMA.solution` veya `OMA.disproof` eksikliğini bildirdi.
- Bir sonraki adım `finish` parametresinin tipini ek varsayımsız ispatlamak. Bu yapılmadan `close_of_joint_density` hedefin doğrudan ispatı olarak kullanılamaz. Sonrasında `OMA.solution` için bu lemmayı kanıtlanan argümana uygulayıp tam lint ve guard kontrollerini tekrarla.

## Açık kalan

Bu iki yoğunluk tanığının birlikte varlığı henüz çelişki değil. Ortak yarıçaplı iki noktanın diğer yoğun yarıçapların merkeziyle aynı olduğu varsayılamaz. Uygun beşliyi çıkaran geometri adımı eksik. `OMA.solution` henüz yok. PR açılmadı.

Yalnızca doğrulanmış ispat dosyası PR'a girecek. Bu dosya yerelde kalacak.

## 14 Aralık 2026 • İki yoğun noktanın ortak komşuları

`finish` açık. LTS Wiki [frontier](https://wiki.lefttosolve.com/api/frontier/Erdos827.erdos_827.variants.n_five_le) yine tek açık yaprak olarak `Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H1.R1.H2.R1.H3.R2.H2` gösterdi. #267776 ve #273446 başvurularında bu yaprak için yalnızca alt indirgeme dosyaları var.

### Kaynak kontrolü

- [H2 çalışma notları](https://lefttosolve.com/api/desk/board?problem=Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H1.R1.H2.R1.H3.R2.H2&since=0) içinde @thehalvo #2470824 en büyük yarıçapın üçgenlerini iç disk paritesine göre iki renge ayırıyor. Enerjiyle seçilen yarıçap en büyük olmak zorunda değil. #2472160 ve #2473034 yoğun bir yarıçap sınıfı veriyor. #273446'daki ayrım iki geometri sorusunu açık bırakıyor.
- @bnb9001'in `R1.H3.R3` ve `R1.H3.R3.H1.R1` sayımları tek bir kirişte en çok iki tamamlayıcı olduğunu ve toplam eksikliği kullanıyor. Aynı yarıçapa ait iki farklı tepenin ortak komşularını bir dik koniğe yerleştiren bir lemma bulamadım. DavidZag'ın `fan_path3_dichotomy` sonucu aynı sıralı üç kenarlı yola ait tepeleri sınırlıyor. Ortak komşular aynı yolu oluşturmak zorunda değil.
- `R2.H1` içindeki `ConicSelection.rectangular` merkez simetrisiyle eşleşmeyen 10 nokta istiyor. `OMA.DiskIncidences.apex_geom` için dört kenarlı çevrim gerekiyor. Maksimum derece iki olduğunda açık yollar da mümkün. `OrderedSeven` için gereken sıralama disk kesişiminden gelmiyor.

### Yeni Lean sonucu

Ana dosyaya dokunmadan, Git'in yok saydığı `.oma/formal-conjectures/` altında çalıştım. `Profile827Checked.lean` önceki dosyanın `shared_dense` sonuna kadar aynı metnini içeriyor.

- `DenseLens827.lean` içindeki `lens_budget`, `lens_moments`, `lens_column` ve `LensIntegration827.lean` içindeki `heavy_lens`, `RadiusEnergy.shared_lens` tamamlandı.
- `X` genel konumda 37 nokta içeriyorsa ve istenen beşli yoksa bir r ve iki farklı a,b seçilebiliyor. Her iki fanın en az 13 kenarı var. **En az beş farklı x, hem a ile hem b ile birer r-yarıçaplı üçgene katılıyor.** Böylece x iki kapalı 2r-diskinin kesişiminde. Her x iki çizgede de en az bir kenarın ucu.
- Üstelik **aynı r** için k(x) = d_r(x), L(k) = en yakın 12 katına uzaklık ve D = H2'deki toplam çift eksikliği (`pairDeficit`) olmak üzere
  `(4196711 + 249 D) Σ k(x) < 23310 Σ (13 k(x)² + 10 L(k(x)))`.
  Bu koşul `CircumradiusProfile.concentrated`. Kaynak alt sınır `56 S ≥ 16763220 + 1076 D` ve her noktada toplam yuvarlama kaybı en az 6. D sıfır olsa dahi S ≥ 299344.
- Sayımın ana fikri şu. m yoğun nokta, n aktif nokta ve t(x) yoğun tepelerden kaçının x'i komşu olarak kullandığı olsun. T = Σt ve Q = Σt². Her iki yoğun tepenin en fazla dört ortak komşusu varsa Q ≤ T + 4m(m−1). Ayrıca 3T ≤ Q + 2n ve Cauchy–Schwarz ile T² ≤ nQ. m ≥ 2 için 355T ≤ 4591m + 157n elde ediliyor. Her yoğun tepede k ≤ 28 olduğundan nokta başına sonlu maliyet tablosu bu sınırı yukarıdaki kesin eşitsizlikle çeliştiriyor. m ≤ 1 durumu önceki `charge` lemmasıyla kapanıyor.
- Lean 4.33.1 ile iki yerel dosya da sıfır hata ve uyarı ile derlendi. `#print axioms RadiusEnergy.shared_lens` sonucu yalnızca `propext, Classical.choice, Quot.sound`. Yeniden çalıştırmak için `.oma/formal-conjectures` dizininde önce `lake env lean -o .lake/build/lib/lean/DenseLens827.olean DenseLens827.lean`, sonra `lake env lean LensIntegration827.lean`. `Profile827Checked.olean` yoksa önce aynı -o kalıbıyla onu derle.

### DEAD END — ortak beş komşu ve iki tepe içinde seçim

Tekrarlanabilir yerel kontrol için depo kökünde `python -X utf8 .oma/Lens827Certificate.py` çalıştır. İkinci, daha güçlü örnekte a = (4,3), b = (−4,−3), ortak beş nokta C = {(6,2),(−6,−2),(12,1),(−12,−1),(3,4)}. Bu yedi nokta xy = 12 üzerinde yalnızca dört merkez simetrisi sınıfı oluşturuyor. Her beşli z ve −z içeriyor. Kalan üç noktadan ikisini seçince z ve −z ile kurdukları iki üçgen eşit yarıçaplı. Gerçekten (t,12/t) parametresinde R² = ∏_{i<j}(144 + (tᵢtⱼ)²) / (576(t₁t₂t₃)²). **Yedi noktanın 21 beşlisinden hiçbiri uygun değil.**

Yapı 37 noktaya genişliyor. Bir v tepesi ve r yarıçapında, her zorunlu x için v ve x'ten geçen iki çemberin v'ye göre merkez vektörlerini al. Ardışık x'ler arasında bir yeni r uzunluklu vektör kullan. Ardışık merkez vektörleri u,w için v+u+w iki çemberin ikinci kesişimidir. Bu işlem (a,10), (b,10), (a,11) için üç ayrı 13 kenarlı açık yol üretiyor. Üçünün de destek kesişimi tam C. Son üç noktayı ekleyince genel konum korunuyor ve hiçbir dik konik yediden fazla nokta taşımıyor. Sıfır olmama testleri p = 1000000000393631 modunda tutarlı asal karekök seçimleriyle yapıldı. Gerçek eşitlikler merkez formülünden ve hiperbol özdeşliğinden geliyor. Bu hesap Lean dışındaki bir sınama.

**Örnek yalnızca yerel seçim adımını çürütüyor.** Tüm kümede uygun beşli var (betikteki sıfır tabanlı indisler 0,1,2,7,9). S ≤ 730 ve EX ≤ 39. r = 10 için Σ k = 78, Σ(13 k² + 10 L) = 6676 < 180·78 = 14040. Dolayısıyla aynı yarıçap için `concentrated` da başarısız. Sadece yerel yol, komşuluk, iki farklı yoğun yarıçap ve konik koşullarıyla hedefin bu yedi noktada bulunamayacağını gösteriyor.

### Devam noktası

`finish` içinde beşli olmadığını varsay ve `shared_lens size gp bad` ile **yeniden** r,a,b seç. Aynı r için `concentrated` koşulunu koru. Tam geometrik engel, kesişim dışındaki üçgenler ve diğer yarıçaplardan gelen D ile bu seçilmiş sınıfın derecelerini ilişkilendirmek. Eşdeğer geometrik dilde X merkezli r çemberlerinin üçlü kesişimlerini sayıyoruz. k(x), x merkezli çemberin üzerindeki üçlü kesişim sayısı. Dördüncü bir çember aynı noktadan geçemez. Beş ortak komşu olduğunda ya bu sınıf için yukarıdaki eşitsizliğin tersini ya da yedi nokta dışına da çıkabilen bir seçim lemmasını kanıtlamak yeterli. Bu son çıkarım henüz yok.

`proofs/` dosyasının SHA-256 değeri değişmedi. `tools/lint.py --code` geçti. Tam lint yalnızca `OMA.solution` eksikliğini bildirdi. Çözüm için `#oma_guard` ve aksiyom denetimi yapılamadı. LTS çalışması `too_hard` ile serbest bırakıldı. Commit, push veya PR yok. Yerel denemeler ve bu günlük PR'a eklenmemeli.

## 14 Aralık 2026 • #294651 sonrasındaki yerel H2 çalışması

Dal `work/erdos827-r2-h2`, başlangıç `f59338736d229d46ff2cdb8b63e52a5dba96af41`. Hedef, `reductions/Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H1.R1.H2.R1.H3.R2.H2.R2.lean` içindeki **H2**. Bu yaprağın varsayımlarını kullanıyoruz. Üst düğümü çözmek için gereken diğer hipotez H1 ayrı. PR dalına, eski `proofs/` prototipine ve reduction dosyasına değişiklik yapılmadı.

Kök dizindeki `local_H2.lean` gerçek `OMAReductions.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R3_H1_R1_H2_R1_H3_R2_H2_R2` modülünü import ediyor. `LocalH2.h2_iff_remaining` ek zorunlu koşulları içeren seçim probleminin H2'ye eşdeğer olduğunu gösteriyor. **H2 hâlâ açık.** `Remaining` için beşli seçimi eksik. 

### Aynı r için enerji hesabı

X genel konumda 37 noktalı. k(x) verilen r yarıçaplı üçgenlerdeki derece, m = k(a), n = k(b). Diğer 35 derece en çok 12. w(d) = 13d² + 10 dist(d,12ℤ). D, her kirişteki 34 eksi sıralı farklı eş yarıçaplı üçgen çifti sayısının toplamı. H2 doğrudan (4196711 + 249D) Σk < 23310 Σw koşulunu veriyor. D bütün yarıçaplardan geliyor. `shared_lens` ile tanıkları yeniden seçmek tam iki yoğun nokta koşulunu kaybettirebilir.

- `single_price` ve `large_pair` tek fanın her hafif köşedeki insidansına 144 yüklüyor. m ≥ n ise 468m + 180n < w(m) + w(n) + 288. 13…24 ve 24…35 aralıklarında doğrusal üst sınırlarla **m + n ≥ 49**, yani en az bir derece ≥ 25.
- `union_price` iki fanın birleşimindeki üçgenleri birer kez sayıyor. En fazla iki üçgen her iki tepeden geçer. Hafif bir x'in birleşimdeki insidansı z(x) ≤ min(k(x),4). Eğer u Σk < v Σw ve 0…12 aralığında v w(d) + t min(d,4) ≤ u d ise (u + 2t)(m+n) < v(w(m)+w(n)) + 6t.
- `deficit_bound` (u,v,t) = (4713884,23310,3232572) seçimiyle **D ≤ 2076** veriyor. D ≥ 2077 olsaydı her tepe (u + 2t)d − v w(d) ≥ 9718128 maliyet getirirdi. Bu iki maliyetin toplamı 6t'yi aşıyor.
- `saturated`, `full_fan` ve `all_shared` (4692719,23310,3169077) seçimiyle **D ≥ 1992 ise m = n = 36** olduğunu gösteriyor. Her iki fanın her köşesi iki kenara katılıyor, iki tepe dışındaki **35 noktanın tümü ortak**.

### Geometrik sonuçlar ve sınamalar

- `strict_lens` ve `lens_distance` ile dist(a,b) < 4r. Eşitlik durumunda iki ortak komşu da aynı orta nokta olurdu. `shared_path` iki fanda da y–x–z yolu varsa y + z = a + b olduğunu kanıtlıyor. Dört üçgenin merkezlerine `DiskIncidences.chord_sum` uygulanıyor. Ortak komşu sayısı bu iki ortak kenarı vermiyor.
- **DEAD END • Yalnızca iki fan ve 12 ortak komşudan çevrim veya dik hiperbol çıkarma.** Depo kökünden `python -X utf8 .oma/Lens827Twelve.py`. a = (0,0), b = (5,0), r = 2. Altı çift r-çemberinin iki kesişimi 12 ortak komşu veriyor. Diğer merkezler üzerinden iki fanda da yedi ek kenar, sonra dokuz serbest nokta ekleniyor. İki fan 13'er kenarlı açık yolların birleşimi. Genel konum korunuyor ve hiçbir dik konik dörtten fazla nokta taşımıyor. dist(a,b) > 2r de mümkün. Gerçek çember üyelikleri merkez formüllerinden geliyor. Bağımsız kare sınıfları kontrol edilip p = 1000000000000259 modunda sıfır olmayan determinantlarla istenmeyen eşitlikler dışlanıyor. Σw = 6832 < 180 Σk = 14040. Bu örnekte 0,1,2,4,6 uygun beşli. Örnek yalnızca yerel geometrik zorlamayı sınar.
- **DEAD END • Sadece derece, kiriş kapasitesi ve toplam enerji ile çelişki.** `python -X utf8 .oma/Lens827Colors.py`. ℤ/37 üzerinde üçlüye toplamının ± sınıfı rengini ver. Rengi ±3 olup 1 veya −1 içeren üçlüleri tek yeni renge ayır. Bu rengin iki fanı 36'şar köşeli açık yollar. 35 ortak komşu var. k profili 2×35, 29×4, 6×3. D = 1348, Σk = 204, Σw = 39944. Sıkı eşitsizlik farkı 6492588. B = 10495 kötü dörtlü, S = 751722. Hem 46B + S = 1234492 ≥ 778554 hem 56S ≥ 16763220 + 1076D hem S + 18D ≤ 803862. Burada **soyut renkler** var. Düzlemde gerçekleşebilirlik iddiası yok. 0,1,2,4,7 bir gökkuşağı beşli. Bu iki deney H2'yi çürütmüyor.

### D sınırının diğer yarıçaplara etkisi

Bir üçgenin üç kenarının her biri için aynı kenarı ve aynı çevrel yarıçapı paylaşan farklı bir üçgen varsa onu `closedTriangles X` içinde sayıyoruz. `count_partners` bir kiriş üzerinde aynı yarıçaplı en çok iki üçgen olduğu için sıralı çiftleri ilk üçgenleriyle sayabiliyor. Tam eşleşmiş üçgen sayısı F olsun. En az 22644 − D eşleşmiş kiriş-üçgen insidansı var. Bunların sayısı en çok 2·7770 + F. Dolayısıyla **F ≥ 7104 − D ≥ 5028**. Bu üçgenlerin hepsine tek bir yarıçap atfedilemez. Soyut renk modelinde F = 6222.

`rich_chords` iki tanık çıkarıyor. 3F ≥ 15084 olduğundan bir kiriş en az 23 tam eşleşmiş üçgene ait. Ayrıca her kirişte iki üçgeni de tam eşleşmiş sıralı çiftleri sayarsak toplam en az 6F − (15540 + F) ≥ 9600. Böylece bir kiriş üzerinde en az 15 sıralı çift var. Lean'deki `RichChords` ifadesi bu iki kardinaliteyi veriyor. Bunun matematiksel sonucu, ikinci kirişte en az sekiz ayrı yarıçap bulunması. Her yarıçap en çok iki sıralı çift barındırabilir. İki kirişin aynı olduğu veya {a,b} olduğu bilinmiyor. Soyut renk modelinde iki kardinalitenin maksimumları da 32.

### Kontrol ve devam

- `.oma/formal-conjectures` dizininde `lake env lean -j2 -DautoImplicit=false -DrelaxedAutoImplicit=false ../../local_H2.lean` komutu Lean 4.33.1 ile çıkış kodu 0 verdi. Hata, uyarı veya `sorry` yok. Sekiz `#print axioms` satırında, `LocalH2.h2_iff_remaining` ve `LocalH2.rich_chords` dahil, yalnızca `propext`, `Classical.choice` ve `Quot.sound` var. Bu denetim tamamlanan lemmalar içindir. H2 ispatı mevcut değil.
- Bir sonraki somut hedef `LocalH2.Remaining`. `LocalH2.h2_iff_remaining.mpr` ile bu hedefi H2'ye bağla. Yeni kirişlerden birini kullanırken sekiz ayrı yarıçapın her birinde iki üçgenin **diğer dört kenarı** için de aynı yarıçaplı birer eş var. Kiriş uçları u,v ve tamamlayıcılar x,y ise uvx, uvy çemberlerinin merkezleri p,q için p+q=u+v. Önce diğer dördünün merkezlerini de `DiskIncidences.chord_sum` ile yaz. Buradan ya zorunlu nokta çakışmalarını sınırla ya da beşli seç. Farklı yarıçaplara ait tamamlayıcıların aynı dik hiperbol üzerinde olduğu sonucunu varsayma. İki fan arasında `shared_path` için gereken ortak kenarlar da otomatik gelmiyor.
- Çalışma yerel kaldı. İki sayısal sınama dosyası git tarafından yok sayılan `.oma/` altında. Commit, push ve PR yok.

## 14 Aralık 2026 • Tam eşleşmiş kirişlerden beşli seçimine

`work/erdos827-r2-h2` dalında yerel çalışma. `LocalH2.Remaining` ve `h2_iff_remaining` ifadelerine dokunulmadı. Yeni lemmalar mevcut varsayımlardan çıkarılıyor. **Remaining ve H2 henüz açık.** Depo kökünden çalıştırılan aşağıdaki Python sınamaları yerel geometrik iddiaları ve sayısal koşulları ayrı ayrı deniyor. Hiçbiri H2'ye karşıörnek değil.

### A ve B • Tek bir zengin kirişin sınırları

- `python -X utf8 .oma/Chord827Ortho.py` ile u = (−1,0), v = (1,0) ve 17 çift x = (t,h), y = (t,(1−t²)/h) kullanılıyor. Her u,v,x,y bir diklik merkezi sistemi. Dört üçgenin yarıçapları aynı. 37 nokta genel konumda. uv üzerinde **34 tam eşleşmiş üçgen ve 17 ayrı yarıçap çifti** var. Hiçbir dik konik altıdan fazla nokta taşımıyor. Dolayısıyla tam eşleşme, yüksek sayıda bile, 19 noktalı hiperbol zorlamıyor. Her iki uç ve üç tamamlayıcı ile 5440/5984 uygun beşli var. İki ucu dışarıda bırakan 278256/278256 seçim uygun. D = 22440.
- `python -X utf8 .oma/Chord827Hyperbola.py` ile H(t) = (t,1/t), u = H(2), v = −u, sekiz çift ±H(tᵢ). Kirişin iki çemberindeki tamamlayıcılar birbirinin negatifi. u ve H(t) üzerinden geçen diğer eş yarıçaplı çemberin merkezi u + f(t), burada f(t) = (H(t) − H(−1/(4t)))/2. v tarafında merkez v + f(t). u + f(tᵢ) ve v + f(tᵢ₊₁) merkezli çemberlerin bir kesişimini ve negatifini eklemek döngü boyunca bütün ek kenarları eşliyor. Böylece 18 konik noktası, 16 yeni nokta ve üç serbest nokta var. İstenmeyen eşitlikler bağımsız kare sınıflarıyla p = 1000000000004851 modunda dışlandı. Çekirdekteki yarıçap kareleri ayrıca rasyonel aritmetikle hesaplandı.
- **DEAD END • Sekiz çiftin kendi kiriş uçlarında seçim.** İkinci örnekte tam eşleşmiş sekiz çift, genel konum ve en çok 18 noktalı dik konik birlikte mümkün. 16 tamamlayıcıdan seçilen her farklı x,y için R(uxy) = R(vxy). Hiperbol formülü parametrelerin yalnızca karelerine bağlı. Dolayısıyla iki uçla **0/560** uygun beşli var. Yalnızca tamamlayıcılardan **1792/4368** uygun seçim var. D ≥ 20020. Farklı yarıçapların eşlerini aynı `shared_path` yolunda birleştirmek geçerli değil.

### C • Doygun durum

- `saturation_floor` ile her hafif derece en az 3 ve en az 33 tanesi en az 4. İki fanın aynı köşedeki iki artı iki insidansı en fazla bir üçgeni ortak sayar. Bu ortak üçgenin a,b,x olması gerekir. Toplamda en fazla iki kez olabilir.
- `saturation_cost` ve `high_profile` ile D ≥ 1992 olursa D ≤ 2059 ve en az 8 hafif köşenin derecesi 12. D ≥ 2024 için en az 17, D ≥ 2058 için en az 33. `even_deficit` sıralı çiftleri tersleriyle eşliyor. Sonuç olarak `sharp_profile` **D ≤ 2058 ve F ≥ 5046** veriyor. Burada F tam eşleşmiş üçgen sayısı. **D ≤ 1991** tarafında `low_chord` ile **F ≥ 5113** ve bir kirişte **en az 24** tam eşleşmiş üçgen var.
- **DEAD END • Tek-çift paritesiyle yüksek D'yi elemek.** `python -X utf8 .oma/Chord827Parity.py` iki 36-çevrimiyle 35 ortak komşu, ortak komşular arasında hiç ortak kenar olmaması ve ortak ikili derece en fazla iki koşullarını birlikte gerçekleştiriyor. Seçilen renk için 158 üçgen ve 2×36, 33×12, 2×3 derece profili var. Enerji farkı D = 2058 için +166938. D burada dışarıdan verilen bir parametre. Diğer renklerin bu D'yi gerçekleştirdiği veya şeklin düzleme yerleştiği ileri sürülmüyor.

### Yeni seçim lemmaları

- B = {u,v} için `tips X B` tam eşleşmiş uvx üçgenlerinin x noktaları. `opp X B` kümesinde R(uxy) = R(vxy) veren {x,y} kirişleri var. n ve m bu iki kümenin boyutları olsun. `opp_budget` bütün B'lerde 2 Σm ≤ 23310 veriyor. Her karşı kiriş için iki sıralı çift sayılıyor. `tip_sum` ise Σn = 3F. Bu ikisi birlikte `favorable_chord` ile 128 + 4m < 9n olan bir kiriş seçtiriyor.
- `sparse_selection` sonlu Turán sınırını köşegen dahil yasaklı sıralı çiftlerle kanıtlıyor. İlk yasaklar aynı R(uvx) ve karşı kiriş eşitliği. n tamamlayıcıda en fazla 2n + 2m yasak var. `first_selection` ile yedi farklı yarıçap ve her ikili için R(uxy) ≠ R(vxy) sağlanıyor.
- `cross_one` ve `four_faces` diğer dört çakışmayı da yasaklıyor. x sabitken ux ve vx kirişlerinde en çok birer ek eş olabilir. Ters yönlerle birlikte bu, N noktalı bir altkümede toplam üst sınırı 6N + 2m yapıyor. `clean_selection` bu sayı k ile çarpılınca N²'den küçükse k+1 uyumlu nokta üretiyor.
- **`three_and_six`** aynı B üzerinde en az 15 tam eşleşmiş tamamlayıcı, yukarıdaki yedi nokta, ayrıca üç tam eşleşmiş tamamlayıcının her ikilisiyle uygun bir dörtlü ve beş serbest tamamlayıcının her ikilisiyle uygun bir dörtlü veriyor. Üç seçimin iç içe olması gerekmiyor. Başka bir B için m ≤ 17 seçilebildiğinden 6 serbest noktanın **15 ikilisi de** uçlarla birlikte dört farklı yarıçap veriyor. Bu ikinci kirişin birinciyle, `rich_chords` tanıklarıyla veya yoğun nokta çiftiyle aynı olması gerekmiyor.

### Kesin açık adım

B = {u,v} ve uyumlu x,y,z için üç dörtlüdeki kontroller 45 yarıçap karşılaştırmasının 18'ini kapsıyor. Kalan 27 karşılaştırma şu gruplara ayrılıyor.

1. uvx ile uyz veya vyz ve döngüsel benzerleri (6).
2. uxy ile uxz gibi tek bir uçta kalan iki üçgen (6).
3. uxy ile vxz gibi farklı uçlarda kalan iki üçgen (6).
4. xyz ile diğer dokuz üçgen (9).

`python -X utf8 .oma/Chord827Ortho.py --collision` sınamasında u,v indisleri 0,1. 2,4,6,8,10,12,14 tam eşleşmiş yedi tamamlayıcı ve bunların tüm 21 ikilisi uçlarla uygun dörtlüler veriyor. Buna rağmen x,y,z = 2,4,6 için z = u+x−y seçimi R(uxy) = R(uxz) zorluyor. İki yarıçapın karesi tam olarak 10729930717017125/1301516832682178. Bu yalnızca keyfî bir üçlü seçiminin yetersizliğini gösteriyor. Aynı kümede başka seçimler başarılı.

Sonraki oturumda `three_and_six size gp many` ile 6 serbest noktanın 20 üçlüsünü veya ilk kirişteki seçimleri kullan. Hedef 27 karşılaştırmanın hepsinde eşitlikten kaçan **aynı** üçlüyü bulmak. Bunu sağlayacak ek küresel sayım veya geometri henüz yok.

### Son kontrol

`.oma/formal-conjectures` altından `lake env lean -j2 -DautoImplicit=false -DrelaxedAutoImplicit=false ../../local_H2.lean` Lean 4.33.1 ile çıkış kodu 0. Sıfır hata, uyarı ve `sorry`. `#print axioms` ile kontrol edilen 12 sonuç yalnızca `propext`, `Classical.choice` ve `Quot.sound` kullanıyor. Bu sonuçlara `sharp_profile`, `low_chord`, `first_selection` ve `three_and_six` dahil. H2 için tamamlanmış bir teorem beyan edilmedi. #294651 dalı ve reduction dosyası değişmedi. Commit, push, PR yok.

## 15 Aralık 2026 • Altı tamamlayıcıdan küresel dış seçime

Yerel dal `work/erdos827-r2-h2`, başlangıç `f59338736d2`. Aşağıdaki deneyler `.oma/Tip827Coverage.py` ve `.oma/Tip827Outside.py` ile `python -X utf8` kullanılarak tekrarlanabilir. Koordinat hesapları tamsayı ve `Fraction` kullanıyor. Genel konum, doğrusal ve çembersel determinantlarla kontrol edildi.

### Test 1 • Sabit iki uçta seçim

- Önceki `three_and_six` sonucunun ikinci kısmı bir B = {u,v} ve altı noktalı W veriyor. Her iki tamamlayıcı B ile temiz bir dörtlü oluşturuyor. İlk kısmın tanıkları farklı olabilir.
- u = (0,0), v = (1,0) ve sırasıyla W = {(-6,-2), (-3,-6), (-3,-5), (0,1), (1,7), (3,-3)} için 15 dörtlü de temiz. Buna karşın iki ucu içeren **20 beşlinin tümü bozuk**. 18 beşlide birer, ikisinde ikişer eşitlik var. 16 beşli bir dörtlü üzerinden eleniyor. Dört beşlide bütün dörtlüler temiz, çakışan üçgenler tek köşede kesişiyor.
- Bir sabit üçgen çiftinin eşitliği en fazla **bir** tamamlayıcı üçlüsünü eler. İki üçgenin birleşimi üç tamamlayıcının hepsini içermezse eşitlik zaten temiz bir dörtlünün içinde kalır. Öte yandan aynı yarıçapta farklı üçgen çiftleri bulunabilir. Örnekte yarıçap karesi 25/2 olan sınıf tek başına 12 farklı seçimi eliyor.

### Test 2 • Daha fazla tamamlayıcı ve daha az karşılaştırma

- İlk üç dörtlü 45 karşılaştırmanın 18'ini eliyor. Kalan iki dörtlünün de temiz olması 12 karşılaştırmayı daha eliyor ve **15** kalıyor. Her olası ortak köşe için öteki dört noktayı iki çifte ayırmanın üç yolu var. İki ya da üç köşede bu eşitliklerin hiçbiri yoksa sırasıyla **9 veya 6** karşılaştırma yeterli.
- `low_chord` içinde 24 tam eşleşmiş tamamlayıcı bulunması, bunların ikişer ikişer temiz olduğunu söylemiyor. `clean_selection` için 7 nokta seçtirecek 6(6n + 2m) < n² koşulu m = 0 iken bile n ≤ 35 için sağlanmıyor. `.oma/Tip827Scan.cpp` ile sınırlı kafes taramasında (11,1) ve (13,3) parametreleri için en çok altı tamamlayıcılı sabit uç karşıörneği görüldü. Bu, düzlemin tamamı için üst sınır değil.
- GF(8) soyut testinde n = 6,7,8 için tüm dörtlüler temiz ve her iki ucu içeren 20,35,56 beşlinin her birinde tam bir çakışma var. Ortak köşe her zaman bir tamamlayıcı. W içindeki üçgenlere özel renk atanmış olduğundan W içindeki bütün beşliler uygun. Bu model Öklid gerçekleşmesi iddia etmiyor.
- Yüksek D kolunda `saturated` ve `all_shared` hâlâ iki tam fan ve 35 ortak komşu veriyor. Tek renkli parite deneyi diğer yarıçapları belirlemiyor. Bu kol için doğrudan çelişki bulunmadı.

### Yol 1 • İki ucu birlikte almayan beşliler

- İlk örnekte u,v indisleri 0,1. Sabit uçlu 22 çakışmanın tümünde u birleşimde, 12'sinde iki üçgenin kesişiminde. u silinince bu 22 tanığın hepsi kayboluyor. Kalan kümede yeni seçimlerin başka eşitlikleri hâlâ olabilir. W içinde 0/6, yalnız u eklenince 0/15, yalnız v eklenince **4/15** uygun seçim var. Bunlar (1,2,3,4,6), (1,2,4,5,6), (1,3,4,6,7), (1,4,5,6,7).
- **DEAD END • Her temiz altılıdan bir dış beşli çıkarmak.** u = (28,31), v = (11,−32), H(t) = (t,60/t), W = {H(±2), H(±3), H(±4)}. Uçlarla birlikte 15 dörtlü temiz. W içindeki her dört nokta bir antipodal çift içeriyor. Üçgenin böyle bir köşesini antipoduyla değiştirmek, diğer iki köşe bu hiperboldeyken yarıçapı korur. Bunu 15 dörtlüde de tam aritmetikle kontrol ettim. Sonuç olarak her dış beşli bozuk, **0/36**. Burada her iki ucu içeren **20/20** seçim uygun. Bu iki farklı karşıörnek birlikte tüm beşlileri bozan tek bir örnek oluşturmuyor.
- İkinci örnekte her uvx üçgeninin üç kenarı için de çevrel merkezi ilgili kenarın orta noktasında yansıttım. Her yeni çembere genel konumu bozmayan bir rasyonel nokta ekledim. Kümeyi 37 noktaya tamamladım. Altı uvx üçgeni de tam eşleşmiş, fakat toplam F = 14 ve D = 22492. Bu küme H2 koşullarını taşımıyor.
- Aynı hiperbolde yedinci ve sekizinci nokta olarak H(5) ve H(−5) eklenirse yalnız W içinde 0/21 ve 0/56 sonuçları geliyor. v ile sırasıyla 8/35 ve 16/70 uygun seçim var. Yedi tamamlayıcı ve v = H(−5) seçilirse W içinde ve v eklenince 0/21 ile 0/35, u eklenince 8/35.
- **Sekiz tamamlayıcı ve önceden seçilmiş bir uç için daha güçlü örnek.** Şimdi H(t) = (t,1/t), u = (28,31), v = H(1/15). W, t = ±6, ±12, ±3/10, ±15/4 parametreleriyle sekiz noktadan oluşuyor. B ile 28 dörtlünün hepsi temiz. W içinden beş nokta seçilince mutlaka antipodal çift var. v ve dört nokta seçilirse antipodal çift içermeyen tek durum her çiftten birini almak. Bu durumda v ile ilk iki ve son iki sınıfın oluşturduğu üçgenlerin yarıçap kareleri işaretlerden bağımsız ve tam olarak **1232993/11520**. Böylece u silinince **0/56 + 0/70**, v silinince u'lu seçimlerde 16/70 gökkuşağı var. Bu, hangi ucun silineceğini serbest bırakan daha kuvvetli soruyu sekiz tamamlayıcı için karara bağlamıyor.
- Bu örneği de yansıyan çemberlerle genişlettim. 37 noktada sekiz uvx üçgeni tam eşleşmiş, F = 40, D = 22252. Yalnız uvx'in tüm kenarlarının eşleşmesi kontrol edildi. Aynı yarıçapta ikinci tamamlayıcının da tam eşleşmiş olması veya `rich_chords` tanığının bütün şartlarının bu kirişte sağlanması iddia edilmiyor.
- Daha kuvvetli bir soyut testte N = 8,9,10 noktanın üçlüleri toplamları mod N ile renklendirildi. Her dörtlü temiz, hiçbir beşli uygun değil. N = 10 için bir beşlinin on farklı renk vermesi halinde renklerin toplamı 45 olurdu. Her köşe altı defa sayıldığı için toplam mod 10 çift olmalı. Bu engel soyut, düzleme yerleşim iddiası yok.

### Test 3 ve Yol 2 • Küresel kısıt

- Önceki 37 noktalı diklik merkezi örneğinde D = 22440, hiperbol örneğinde D ≥ 20020. Yeni altı tam eşleşmeli örneğin de D değeri yüksek. Üçü de `sharp_profile` sonucundaki D ≤ 2058 ve F ≥ 5046 koşullarının birlikte sağlandığı duruma örnek olamaz.
- E, her dörtlüsü temiz beşlilerin sayısı. Bir beşlide eş yarıçaplı iki farklı üçgenin tek ortak köşesi z ise z'ye o beşlide bloke diyoruz. A, E üzerindeki bloke köşe sayılarının toplamı. Aynı beşlide aynı köşeyi en çok bir kez sayıyoruz. Temiz dörtlüler sayesinde bir beşlinin gökkuşağı olması **beş köşenin de serbest olmasıyla** eşdeğer.
- İlk tahminler 2E ≥ 212454 + 25D ve 2A + 16D ≤ 758574. Böylece 4E − A ≥ 45621 + 58D ve 2(3E − A) ≥ 91(D − 1332). Serbest köşe sayısı g olan bir beşli için C(g,2) ≥ g − 1 ve g ≥ 3 iken C(g,2) ≥ 3(g − 2). 666 kirişe bölünce `nine_checks` ile bir kirişte en az 69 seçim, D ≥ 1992 için en az 242 seçim var. `six_checks` ise aynı yüksek D aralığında başka bir kirişte en az üç serbest köşeli 136 seçim veriyor. Bu ailelerin tek bir altılının altkümeleri olması gerekmiyor. D > 1332 eşiği üçüncü serbest köşeyi garanti ediyor, beşinciyi garanti etmiyor.

### Lean ile kanıtlanan yeni dış seçim sınırları

Aşağıda X genel konumda 37 nokta. Gökkuşağı beşli bulunmadığı varsayımı altında çelişki arıyoruz. `available X k` her dörtlüsü temiz ve en az k serbest köşesi olan beşlileri sayıyor. `outside X B k` bu aileden B'yi tamamen içerenleri çıkarıyor. Yalnızca önceki altı tamamlayıcıyla sınırlı kalmıyoruz.

- `apex_budget_full` her sabit köşenin en çok 10395 beşlide bloke olabileceğini gösteriyor. Bu yerel üst sınır için gökkuşağı yokluğu gerekmiyor. Gökkuşağı yoksa `RadiusEnergy.at_most_eighteen`, `fan_incidences_le_14P`, `tri_bound` ve `vertex_bound_all` son eşitsizliği ile **2A + 89D ≤ 6E + 75924** elde ediliyor. Dört çevrim ve üçgen katkıları, birden çok eşitlik taşıyan dörtlüler üzerinden ödeniyor.
- `available_budget` için Nₖ = |available X k|. Gökkuşağı yoksa her temiz beşlide en az bir bloke köşe var. Bu yüzden 4E ≤ A + 3N₂ ve 3E ≤ A + 2N₃. Sonuç **N₂ ≥ 22755 + 19D** ve **4N₃ ≥ 89D − 75924**. D çift olduğundan bütün X üzerinde üç serbest köşe artık D ≥ 854 iken zorunlu.
- `outside_budget` herhangi bir B = {u,v} için en çok C(35,3) = 6545 beşli kaybediyor. Böylece **|outside X B 2| ≥ 16210 + 19D** ve **4|outside X B 3| ≥ 89D − 102104**. B önceden sabitlenebilir, örneğin {a,b} alınabilir. Bu beşliler B'den sıfır veya bir nokta içeriyor.
- `outside_split` ile D ≥ 1148 için her B'ye karşı en az 17 üç serbest köşeli aday var. D > 1332 ise parite D ≥ 1334 verir ve her B için sayı en az **4156**. D ≤ 1332 ise **F ≥ 5772 ve aynı kirişte en az 26 tam eşleşmiş üçgen** var. Bu kirişin dışındaki adaylar için de yukarıdaki iki serbest köşe sınırı geçerli. Bu adayların tamamlayıcılarının hepsinin aynı 26 nokta içinde olduğu sonucuna varılamaz.
- `omit_site` ile D ≥ 1992 iken herhangi bir noktayı tamamen silmek en az **1698** iki serbest köşeli aday bırakıyor. `spread_after_delete` ve `outside_spread` ile herhangi bir nokta silindikten sonra kalan temiz beşlilerde fiilen bloke olan köşelerin kümesi S için **20790 |S| ≥ 94644 + 25D**. Dolayısıyla en az beş, D ≥ 1992 iken en az yedi farklı köşe gerekiyor. Tek bir köşeye yığılma küresel bir karşıörnekte yeterli olamaz.
- `passes_iff`, `remaining_count` ve `outside_obstruction` kalan karşılaştırmaları açıkça veriyor. Y içinde k serbest köşeyi S olarak seç. u ∈ S sabitken her x ∈ Y ∖ S için z ∈ Y ∖ {x,u} üzerinde {x,u,z} ve Y ∖ {u,z} üçgenlerini karşılaştır. Tam 3(5−k) karşılaştırmadan en az biri her adayda çakışmak zorunda. Buradaki u beşlinin içinden seçilen bir nokta. Önceden dışlanan kirişin ucu olmak zorunda değil.

### DEAD END • Sayımlar tek başına neden yetmiyor

`.oma/Tip827Outside.py` bütün 1030 çift D değerinde (0…2058) E = 106227 + 25D/2 ve A = 356643 − 7D alarak eski ve yeni toplam eşitsizlikleri test ediyor. A'yı E'ye bölüp taban ve tavan değerleri kadar bloke köşe atamak her seferinde beş serbest köşesi olmayan bir tamsayı dağılımı veriyor. Örneğin D = 1332 için 21312 beşli üç, 101565 beşli iki serbest köşeli olabilir. Bu yalnızca toplamlar için sayısal fizibilite. Bu dağılımları gerçek bir geometrinin, ortak bir renklendirmenin veya H2'nin gerçekleştirdiği kanıtlanmadı.

**Açık adım** `LocalH2.Remaining` ve H2 hâlâ açık. `outside_split` ve `outside_obstruction` ile başlayıp bütün adayları örten çakışmaların aynı 37 nokta üzerinde birbirleriyle uyumlu olamayacağını göstermek gerekiyor. Bir sonraki somut hedef, kesişen iki adayın aynı üçgene dayanan tanıklarını birlikte sınırlamak. Tek bir adaydaki 6 veya 9 karşılaştırmadan birinin bozulabileceğini bilmek küresel örtmeyi engellemiyor.

### Son doğrulama

`.oma/formal-conjectures` içinden `lake env lean -j2 -DautoImplicit=false -DrelaxedAutoImplicit=false ../../local_H2.lean` Lean 4.33.1 ile çıkış 0, sıfır hata, uyarı ve `sorry`. 29 `#print axioms` çıktısının hepsinde yalnızca `propext`, `Classical.choice`, `Quot.sound` var. `Remaining` tanımı ve `h2_iff_remaining` değişmedi. Yerel Python sınamaları `.oma/` altında. #294651 dalı ve reduction dosyası değişmedi. Commit, push ve PR yok.

## 15 Aralık 2026 • Çakışma çizgesi ve seçilen yarıçapın sınırı

### Python ve geometri

`python -X utf8 .oma/Tip827Graph.py` ile adayların tipleri, soyut bir çakışma çizgesi ve kesişen tanıkların düzlemde gerçekleştiği rasyonel örnek kontrol edildi. Ek olarak `python -X utf8 .oma/Chord827Ortho.py` çalıştırıldı.

- Kol A'da Y = {0,1,2,3,4}, üç serbest nokta 0,1,2 alınsın. Kalan altı karşılaştırma 013–234, 023–134, 034–123 ve 014–234, 024–134, 034–124. İlk üç ortak köşe 3, son üç ortak köşe 4 üzerinden. Hepsinde kesişim bir köşe ve birleşim Y. Ortak kenarlı çakışmalar Y'nin dörtlülerinde önceden elenmiş durumda. Dolayısıyla 4156 ayrı beşliyi kapatmak en az 4156 farklı sırasız eşit-yarıçaplı üçgen çifti gerektiriyor.
- S = Σₓ,ₛ dₛ(x)(dₛ(x)−1) sıralı sayımında ortak kenarlı her sırasız çift dört kez, tek köşeli her sırasız çift iki kez geçiyor. Bir kirişteki 35 üçüncü noktadan en çok 34'ü eşleşir. Toplam sıralı ortak kenar sayısı 22644−D. Bu nedenle tek köşeli sırasız çift sayısı S/2−(22644−D). S ≤ 803862−18D ile tavan 379287−8D. D = 1334 için 368615 ve D = 2058 için 362823. Bunlar 4156 sayısının da, E'nin bilinen alt sınırının da üzerinde. `CircumradiusProfile.heavy_lens` girdisi 56S ≥ 16763220 + 1076D bir alt sınırdır.
- Soyut 37 nokta modeli `.oma/Lens827Colors.py` ile aynı renklendirmeyi kullanıyor. D = 1348, seçilen rengin 35 dereceli iki merkezi var. Bu iki merkezi birlikte almayan, her dörtlüsü temiz, en az üç serbest köşeli **98532 bozuk beşli** var. Üçgenleri köşe yapan çizgede bunların 172414 sırasız kenarı var. Sadece 274'ü seçilmiş renkte. 55748 beşlide bir, 11686 beşlide iki, 31098 beşlide üç çakışma görülüyor. 74520 gökkuşağı beşli var. Bu bir soyut kapasite testi. H2'yi çürütmüyor.
- Rasyonel örnekte orijinden geçen beş ayrı birim çemberde ikişer nokta seçildi. Her noktayı, ilgili merkeze bir rasyonel birim vektör ekleyerek ürettim. Orijini paylaşan beş üçgenin her ikisi farklı, dörtlüleri temiz bir beşli oluşturuyor. Bu beş üçgen çakışma çizgesinde K₅ oluşturuyor. 11 noktada üç doğrusal, dört çembersel nokta, paralelkenar veya tek bir dik konikte beş nokta bulunmuyor. Merkez etrafındaki bu yerel kesişmeler tek başına yasak yapı zorlamıyor. Büyük çizgenin aynı şekilde gerçekleşebileceği sonucu çıkmıyor.
- Kol B için diklik merkezi deneyinde aynı uv kirişinde 34 tam eşleşmiş tamamlayıcı mümkün. İçlerinden alınan 278256 beşlinin tamamı uygun. D = 22440 ve toplam F = 68. Bu deney 26 tamamlayıcının geometrik olarak imkânsız olduğu iddiasını eliyor. Düşük D durumunda içlerinden mutlaka bir uygun beşli çıktığını ispatlamıyor.

### Yeni Lean sonuçları

Aşağıda r H2'nin verdiği yarıçap. X'in 37 noktası genel konumda, a ve b dışında r dereceleri en çok 12. Bir karşıörneğin taşıması gereken koşulları çıkarırken her yerde aynı r'yi dışlıyoruz.

- `site_adjacency` tek köşeden geçen 36 kiriş için ortak kenarlı sıralı çiftleri en çok 36 × 34 = 1224 ile sınırlıyor. Bu, `apex_budget_full` içindeki tek köşe tavanını **10395'ten 10251'e** indiriyor. `spread_after_delete` artık 94644 + 25D ≤ 20502 |S| veriyor.
- `footprint X r S` ortak köşesi S'de bulunan iki ayrı r üçgeninin birleşimlerini sayıyor. Aynı beşliyi bir kez sayıyor, dörtlüleri de içerebildiği için bir üst sınır sağlıyor. `footprint_bound` ile |footprint| ≤ 66 |S| + 1128. Bütün X için tavan **3570**.
- **Kol A, D > 1332.** `high_other_radius` herhangi bir B kirişinde, `outside X B 3` ailesinden r ile bozulabilenleri çıkardıktan sonra en az **586 farklı beşli** kaldığını ve bir karşıörnekte her biri için s ≠ r olan bir çakışma gerektiğini ispatlıyor. Daha genel sınır 4 |U| ≥ 89D − 116384. Yalnız r kullanan örtme ihtimali böylece elendi.
- **Kol B, D ≤ 1332.** `low_inside_tips` en çok tam eşleşmiş tamamlayıcı taşıyan bir kiriş B seçiyor. W = tips X B, n = |W| için 7104 ≤ D + 222n ve n ≥ 26. `confined` tanımında önce B'yi tamamen içeren beşlileri, sonra W dışında herhangi bir bloke köşesi olanları ve W üzerinde r ile bozulabilenleri çıkarıyoruz. `confined_budget` ile kalan aile U için 2 |U| ≥ 20370n + 25D − 561466. En düşük garanti D = 1332 ve n = 26 sınırında **727 farklı beşli**. `confined_obstruction` bir karşıörnekte bunların her birinde en az bir çakışma olduğunu, **bütün** çakışma köşelerinin W içinde kaldığını ve bu köşelerde r dışında çakışma gerektiğini kanıtlıyor. Beşlinin tüm noktalarının W'de olması gerekmiyor.
- **Kesişen tanıklar.** `adjacent` ve `partners` çizgesinin köşeleri X'in üçgenleri. Bir kenar için kesişim tek nokta, birleşim her dörtlüsü temiz bir beşli ve ortak yarıçap s ≠ r olmalı. `collision_star` bir karşıörnekte derece toplamının en az 205314 + 25D olduğunu gösteriyor. Her beşli iki yönüyle sayıldı. Her kenarın birleşimi tek olduğundan beşliler arasında aynı kenarı tekrar kullanmak mümkün değil.
- `radius_cost` ile V bütün r üçgenleri olmak üzere 2 |footprint X r X| ≤ 33 |V| + 1728. V'deki üçgenlerin kalan çizgede derecesi sıfır. Bunları ortalamadan çıkarınca `collision_star` tek bir üçgenin en az **27**, D > 1332 ise **32**, D ≥ 1992 ise **34** farklı komşusu olmasını gerektiriyor. Bu sonuç tüm temiz beşlilerden geliyor. Yalnızca yukarıdaki 586 veya 727 beşli üzerinden çıkarılmadı.
- `energyCertificate` ve `further_dense` bütün renkler için S alt sınırını gerçek yarıçaplara taşıyor. d² ≤ 12d + 864·[d ≥ 13] ve her köşede Σd = 630. Seçilen r en çok iki yoğun köşe verebilir. Geriye **en az 48 farklı (nokta, yarıçap) yoğun çifti**, D > 1332 ise **en az 78** kalıyor. Bir noktada en az iki, D > 1332 ise en az üç ayrı ek yoğun yarıçap gerekiyor. Bu noktanın çizgede maksimum dereceye sahip üçgende olduğu veya bu yarıçapların o üçgenin yarıçapı olduğu ispatlanmadı.

### Geometrik sınama ve kalan engel

`python -X utf8 .oma/Tip827Cycle.py` rasyonel birim vektörler vᵢ alıp orijin ile xᵢ = vᵢ₋₁ + vᵢ noktalarını (indisler mod 36) kullanıyor. Orijin, xᵢ, xᵢ₊₁ üçgeninin merkezi vᵢ. Tam kesir hesabında tek tekrarlanan yarıçap 1. Bu sınıfın 36 üçgeni üzerinde her üçgen **31** komşulu ve 558 farklı temiz birleşim var. Genel konum, paralelkenar bulunmaması ve hiçbir dik konikte beş nokta bulunmaması, rasyonel koordinatları asal modüle indirip ilgili determinantların sıfır olmadığını kontrol ederek doğrulandı. D = 22572. Dolayısıyla bu örnek yüksek D kolunun 32 eşiğini karşılamıyor ve H2 örneği değil.

**İki kol da açık.** A'da s ≠ r için en az 32 komşulu bir üçgenin, diğer yoğun yarıçaplar ve D bütçesiyle aynı düzlemde var olamayacağı henüz gösterilmedi. Tek merkezli 36 çevrimi için bulunan 31 sayısı evrensel üst sınır değil. Üçgenin farklı köşeleri üzerinden gelen komşuları ve kısa çevrimleri ayrıca hesaba katmak gerekiyor. B'de 727 beşlinin W'deki ortak köşeleri, B üzerinden gelen tam eşleşmeleriyle ilişkilendirilmeli. Farklı yarıçapların çember merkezlerini doğrudan aynı `shared_path` bağıntısında kullanamayız. Sonraki somut hedef, her q komşusunu p dışındaki iki noktanın kenarı olarak tutmak ve p'nin üç köşesine göre renklendirilmiş bu çizgede farklı renklerdeki yolların ortak noktalarını incelemek.

### Doğrulama

`.oma/formal-conjectures` içinden `lake env lean -j2 -DautoImplicit=false -DrelaxedAutoImplicit=false ../../local_H2.lean` Lean 4.33.1 ile çıkış 0 verdi. Sıfır hata, uyarı ve `sorry`. 38 aksiyom çıktısının hepsinde yalnızca `propext`, `Classical.choice`, `Quot.sound` var. `Remaining` tanımı ve `h2_iff_remaining` değiştirilmedi. Yerel çalışma dalı ile #294651 dalı hâlâ f59338736d2 üzerinde. Commit, push ve PR yok.

## 15 Aralık 2026 • Devralma doğrulaması ve Kol A (`D > 1332`) analizi

### 1. Mevcut durum ve derleme kontrolü

- `work/erdos827-r2-h2` dalında `git status -sb` kontrol edildi (`#294651` dalına dokunulmadı).
- Önceki oturumda eklenen `classify_radius`, `double_excess`, `radius_supply`, `saturated_supply`, `top_third`, `overlap_floor`, `high_overlap`, `high_degree_sum`, `supply_away`, `second_lens` ve `branchA_of_failure` lemmaları dahil tüm `local_H2.lean` (2710 satır) Lean 4.33.1 ile baştan sona derlendi (`lake +leanprover/lean4:v4.33.1 --dir .oma/formal-conjectures env lean -j2 -DautoImplicit=false -DrelaxedAutoImplicit=false local_H2.lean`).
- **Sonuç:** Çıkış kodu 0, **0 hata, 0 uyarı, 0 `sorry`**. Dosya sonundaki **49 `#print axioms`** çıktısının tamamı yalnızca standart `[propext, Classical.choice, Quot.sound]` aksiyomlarına bağlı.

### 2. Devralınan deneyler ve kanıtlanan eşikler

- `.oma/Tip827ThreeColours.py` ile rasyonel örnekte tek renkli 36 çevriminden sabit üçgeni ve iki komşusunu çıkarınca 33 kenar kalıyor. Uçtaki iki kenar kirli dörtlü içeriyor. 31 temiz kenar bir yol oluşturuyor. Üçgeni ayrı bir kenar yapıp diğer noktaları 34 çevrimine koyunca 34 kenarın tümü temiz. Her renkte derece en çok iki. Bir kenarın iki rengi olsaydı iki üçgen aynı dört noktada aynı yarıçapı verirdi. Genel konum ve dik konik testleri geçti. D = 22576.
- `.oma/Tip827TripleFan.py` aynı 34 temiz komşuyu koruyup aynı köşede 1, 6/5, 3/2 yarıçaplarında 35, 13, 13 derece üretiyor. Eşitlikler merkez inşasından, diğer yarıçapların ayrılığı 160 basamaklı aralık hesabından. D = 22576 ve Σd² = 24880. Yerel koşullar birlikte mümkün, H2 bütçesi sağlanmıyor.
- `.oma/Tip827Supply.py` tam sayı ve kesir hesabıyla 62, 27, 21 eşiklerini ve yarıçap sayımlarını sınadı. Lean'de `high_degree_sum` ve `high_overlap` bunları Q ≥ 1307 için kanıtlıyor. `fullOverlap` aynı noktada her iki fandan ikişer farklı üçgen ve birleşimde dört farklı üçgen gerektiriyor.
- `radius_supply` ile Q = 0 için üçüncü yoğun noktalı sütun yoksa Kol A'da en az 31 farklı çift merkezli yarıçap var. `supply_away` seçilmiş r ve yıldız üçgeninin t yarıçapı çıkarılınca 29 tanesini koruyor. `second_lens` Q = D−12 için üçüncü yoğun nokta veya r dışında 62/27/21 koşullu bir ikinci yarıçap veriyor. Bu iki gevşetilmiş eşik gerçek D ile karıştırılmamalı.
- `saturated_supply` gerçek D ≥ 1992 iken H1 tanığı veya en az üç doymuş çift veriyor. `top_third` D ≥ 2054 için H1 tanığını zorunlu kılıyor. `branchA_of_failure` ve `h2_iff_remaining` yeni koşulları `Remaining` ile birleştirdi. D ≤ 2058 ve en az 5046 tam eşleşmiş üçgen de artık doğrudan hedefte. Kol A ve B henüz açık.

### 3. Yeni deneme • Hızlı hedef

- `top_third` ile H2'nin niceleyicilerini karşılaştırdım. H2 yalnızca verilen r için iki yoğun nokta sınırı koyuyor. D ≥ 2054 ve uygun beşli yoksa `thirdSite` tanığının yarıçapı s zorunlu olarak r'den farklı. H1 bir başka açık hipotez. H1 kanıtlanmış kabul edilmeden bu çıkarımdan koşulsuz D ≤ 2053 gelmiyor.

- A1/A2 için ilk ortak çizge kontrolünde ilk sınıfta 35 ortak nokta, 33 dört-vuruş ve sıfır ortak dış kenar çıktı. İkinci sınıfta aynı üçgenin iki renge atanması kontrolü durdurdu. İlk kurulum çoklu yarıçap örneği olarak kullanılamaz.

- A1/A2 ikinci ve son Python çalıştırması geçti. `.oma/Tip827ThreeLayers.py` aynı 37 noktada üç ayrı soyut sınıf oluşturdu. 474 üçgen birbirinden farklı. Her sınıfta dereceler 2×36, 33×12, 2×3. Kiriş başına en çok iki üçgen, 35 ortak nokta, 33 dört-vuruş ve fanlar arasında **sıfır ortak dış kenar** var. D parametresi 2058 alındığında her sütun 166938 payla pozitif. Böylece bu veriler tek başlarına `shared_path` öncülünü zorlamıyor. 7296 üçgen renksiz. D=2058 modelden hesaplanmadı. Bu bir Öklid gerçekleşimi veya H2 karşıörneği değil. Bu denemede başka Python çalıştırılmayacak.

- `intersect_floor` iki alt kümenin kesişimine alt sınır veriyor.
- `cross_overlap` Kol A’da Q = D−12 eşiğinde ya üç yoğun nokta tanığı ya da seçilen yarıçapla en az 17 ortak komşuyu ve en az 5 dört-vuruş noktasını paylaşan ikinci bir yarıçap veriyor.

- `saturation_hits` doymuş fan birleşiminde en az 33 noktada dört ayrı üçgen bulunduğunu sayıyor.
- `top_elsewhere` D ≥ 2054 ve beşli yokken üçüncü yoğun noktalı tanığın yarıçapının r’den farklı olduğunu kanıtlıyor.
- `bound_with_H1` açıkça H1 ispatını girdi alıyor. Bu koşulda beşlisiz durumda D çift olduğundan D ≤ 2052. Koşulsuz bir üst sınır elde edilmedi.
- `saturated_overlap` doymuş çiftin `fullOverlap` kümesinde en az 33 nokta olduğunu doğruluyor.
- `triple_overlap` gerçek D ≥ 1992 eşiğinde H1 tanığı yoksa r dahil üç farklı doymuş yarıçapı birlikte ele alıyor. En az 31 nokta üç çiftin de ortak komşusu, en az 25 nokta üçünde de dört-vuruşlu.
- `centres_injective` aynı yarıçap ve aynı merkezin genel konumda iki ayrı üçgene ait olamayacağını doğruluyor.
- `chord_centres` iki vuruşlu kirişin iki farklı merkezini, merkez toplamını ve uçlar arasındaki uzaklığın 2r’den küçük olduğunu kanıtlıyor.
- `four_centres` x dört-vuruşlu ise dört farklı çevrel merkez p,q,u,v ile p+q=a+x ve u+v=b+x veriyor. x iki açık 2r diskinde. Ortak dış kenar varsayılmadı.

### Sonuç ve doğrulama

- `Remaining` artık `cross_overlap` ve `triple_overlap` alternatiflerini de içeriyor. `h2_iff_remaining` tekrar doğrulandı. Kol A ile `Remaining` açık kaldı. H1 kullanılmadan geçerli üst sınır D ≤ 2058.
- **DEAD END** Ortak nokta sayısı ortak yol vermiyor. İkinci yarıçap D−12 eşiğinde doymuş olmak zorunda değil. 1992 ve üstünde üç doymuş çift çıkarımı yalnız gerçek D’de üçüncü yoğun noktalı tanık yoksa geçerli. Bir sonraki somut engel, en az 25 ortak dört-vuruş noktasında üç yarıçapın merkez toplamlarını aynı düzlemdeki diğer fan üçgenleriyle ilişkilendirmek. Merkezler her yarıçapta ayrı bir çember üzerinde. Farklı yarıçaplar aynı `shared_path` eşitliğine sokulamaz.
- Lean 4.33.1 ile `.oma/formal-conjectures` içinde `lake env lean -j2 -DautoImplicit=false -DrelaxedAutoImplicit=false ../../local_H2.lean` çıkış 0. 2956 satır, 0 hata, 0 uyarı, 0 `sorry`. 59/59 aksiyom çıktısı yalnızca `propext`, `Classical.choice`, `Quot.sound`. Bu turda iki kısa Python çalıştırması yapıldı. `work/erdos827-r2-h2` ve #294651 dalı f59338736d2 üzerinde. Sahneleme, commit, push ve PR yok.

## 15 Aralık 2026 • Düzlemde gerçek dört-vuruş örneği

- **Test 1 geçti.** `.oma/Tip827Euclidean.py` kareköklerle tanımlı 37 gerçek nokta, `.oma/Tip827Euclidean.csv` yaklaşık koordinatları. a=(0,0), b=(1/1000,0), R=1. U(t)=((1−t²)/(1+t²),2t/(1+t²)). Başlangıç merkezleri a+U(t) için t=(3,14,21,32)/100, b+U(t) için t=(57,66,83,97)/100.
- k=0,…,34. i=k mod 4. İlk 32 adımda j=(i+s[⌊k/4⌋]) mod 4 ve s=(0,1,3,2,1,0,2,3). Son üç j değeri 0,1,3. Seçilen merkezler u,v, J(x,y)=(−y,x) için xₖ=(u+v)/2+(−1)^(⌊k/4⌋+1)√(1/|v−u|²−1/4) J(v−u). Ardından aynı iki merkezin yerine a+xₖ−u ve b+xₖ−v konuyor. Her iki yeni çember de kendi sabit köşesinden ve xₖ'dan geçiyor. Aynı yuvanın ardışık kullanımları gerçek üçgen oluşturuyor. k=4,…,30 indekslerinin hepsi iki tarafta hem önceki hem sonraki kullanıma sahip. Böylece **27 gerçek dört-vuruş noktası** var. CSV'deki sayısal indeksleri 6,…,32. Yuvarlanmış CSV eşitlik sertifikası olarak kullanılmamalı.
- İki Python çalıştırması yapıldı. İlkinde ızgaraya yuvarlama kontrolü durdu. İkincisinde 180 basamaklı dış aralıklarla 2²⁵⁶ ölçeğinde her koordinatın hatası bir ızgara adımından küçük çıktı. Üç doğrusal, dört çembersel, paralelkenar ve beş dik konik noktası testlerinde belirsiz veya sıfır determinant sayısı sıfır. Determinantların dereceleri 2,4,6. Ölçekli eşik 10¹⁰ K^(derece−1) koordinat yuvarlama payını aşıyor. Tüm üçgenlerde beklenen 62 birim yarıçaplı üçgen doğrulandı, başka aday yok. R=2,3 için hiçbir üçgen yok. İkinci çalışma bundan sonra aralığı doğrudan float'a çeviren yazdırma satırında durdu. Yazdırma kısmı düzeltildi, iki çalıştırma sınırı nedeniyle yeniden çalıştırılmadı. Dört-vuruş ve merkezlerle ilgili son adımlar inşadan analitik olarak kontrol edildi.
- **Test 2, merkez eşitlikleri.** Aynı x₄,…,x₃₀ noktaları için R=1,2,3 ve h=a,b alınabilir. Merkezler (h+x)/2 ± √(R²/|x−h|²−1/4) J(x−h). Çiftin toplamı h+x. Aynı R'de iki çiftin ortak merkezi olsa a,b,x aynı R çemberinde olurdu. Üçgen taraması bunu dışlıyor. Farklı çiftler istenirse 2 için x₀,x₁ ve 3 için x₂,x₃ de çalışır. Tüm xₖ'lar a'dan en çok 2 uzakta ve seçilen 27 nokta açık diskte.
- **Sınır.** Bu örnek üç yarıçapın merkez eşitliklerinden çelişki çıkmadığını gösteriyor. R=2 ve 3 için gereken üçüncü noktalar yok. Üç gerçek doymuş fan çiftinin `saturationTriple` olarak birlikte gerçekleşip gerçekleşmediği açık. `local_H2.lean` değişmedi. Yeni soyut lemma yok.

## 15 Aralık 2026 • Gerçek üçüncü noktaları olan çoklu yarıçap testi

- İlk çalıştırmada `.oma/Tip827MultiFan.py` geçti. `.oma/Tip827MultiFan.csv` 37 noktanın yaklaşık koordinatlarını, `.oma/Tip827MultiFanTriangles.csv` doğrulanan 104 üçgenin gerçek nokta indekslerini veriyor. Çiftler ±(7,3), ±(−5,11), ±(4,−8). Yarıçaplar sırasıyla 100, 101, 103. Fan dereceleri (16,16), (16,16), (20,20). 6–17 indeksleri dahil 12 nokta üç çiftte de dört-vuruşlu. Bu Test A'nın ortak dört-vuruş seçeneğini sağlıyor. Test B için 6–10 ortak noktalı küçük yapının tek başına yozlaşma zorlamadığını gösteriyor. Tam doymuşluk sağlanmıyor.
- İnşa ±h ve x için h,x ve −h,x kirişlerindeki R-çemberlerinden birer merkez p,q seçiyor. y=p+q−x ile ±y ekleniyor. p ve q üzerinden (h,x,y) ve (−h,x,y), h+x−p ve −h+x−q üzerinden (h,x,−y) ve (−h,x,−y) elde ediliyor. Merkezi tersleme diğer dört üçgeni veriyor. Böylece blokta bütün köşeler gerçek kümeden. 120 basamaklı dış aralıklarla her üçlünün alanı sıfırdan ayrıldı, her dörtlünün üçgenleri arasında ayrık yarıçap aralıkları bulundu ve her R için beklenen liste dışındaki tüm üçgenler elendi. Eşitlikler açık merkez formülünden geliyor.

- Somut tanık x₆=(123,59). R=100 için 0,1 merkez köşeleriyle 8,9 üçüncü köşeleri, R=101 için 2,3 ile 22,23, R=103 için 4,5 ile 26,27 kullanılıyor. Her satırda iki sabit köşe ile iki üçüncü köşenin dört birleşimi de geçerli. Test A'da derece toplamı 62 sağlanmadı. Test B'de 25 ortak nokta ve tüm fanlarda derece 36 şartı açık. D ≥ 1992 veya H2 karşıörneği iddiası yok. Gerçek çoklu örnek bulunduğu için bir Python çalıştırmasıyla duruldu. `local_H2.lean` ve #294651 dalında değişiklik, commit, push veya PR yok.
